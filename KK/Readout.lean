module
public import KK.Plan
public import KK.Core
/-! Reading individual coordinates and transferring selection to ordinary
templates and to templates with empty sorts. -/
@[expose] public section
namespace KK.Select
variable {σ : Sig} {I B : Model σ}

/-- A coordinate of a composite is evaluated with a single domain
element as the accumulator, in the order of the input. -/
theorem scan {X} (F : X → Replacement I B) (xs : List X) (i) (x : I.D i) (a : B.D i) :
    (composeInOrder F xs).map i x a = xs.foldl (fun b j => (F j).map i x b) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons j l ih => exact ih ((F j).map i x a)

/-- The number of scans is the fixed exponent of the node. -/
def passes (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (passes f n x)

theorem read_composite {T : Template} {J : Model T.σ} {q : Bin T.B} {s : T.σ.S}
    (c d : T.B.D s) {vs : List (Var J)} (cv : Covers vs) (sub : Selector (liftTarget q))
    (n i) (x : J.D i) (b : T.B.D i) :
    (composite c d cv sub n).map i x b =
      passes (fun a => (orderedSort s vs).foldl
        (fun v j => (oneStep c d cv sub j).map i x v) a) n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (scan (oneStep c d cv sub) (orderedSort s vs) i x
      ((composite c d cv sub n).map i x b)).trans (congrArg
        (fun a => (orderedSort s vs).foldl (fun v j => (oneStep c d cv sub j).map i x v) a) ih)

theorem scan_length (s) (vs : List (Var I)) : (orderedSort s vs).length ≤ vs.length :=
  List.length_filterMap_le _ _

theorem lift_length (T : Template) {J : Model T.σ} {k} (ub : ∀ i, T.size i ≤ k)
    (s) (c d : T.B.D s) (x : J.D s) (vs : List (Var J)) :
    (liftOrder T s c d x vs).length ≤ k * vs.length := by
  induction vs with
  | nil => simp [liftOrder]
  | cons v vs ih =>
    simp only [liftOrder,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.mul_succ] at *
    rw [Nat.add_comm (k * vs.length)]
    exact Nat.add_le_add (ub v.1) ih

theorem restriction_length {K : σ.S → Type} (sel : ∀ i, I.D i → K i) (vs : List (Var I)) :
    (vs.map (splitVar sel)).length = vs.length := List.length_map _

/-- A plan yields one solution graph on a satisfiable ordered instance,
and no accepted query at all on an unsatisfiable one. -/
def CorrectGraph (B : Model σ)
    (Q : ∀ (I : Model σ) (vs : List (Var I)), Covers vs → ∀ i, I.D i → B.D i → Prop) :=
  ∀ (I : Model σ) (vs : List (Var I)) (cv : Covers vs),
    (Nonempty (Hom I B) → ∃ w : Hom I B, ∀ i x b, Q I vs cv i x b ↔ w.map i x = b) ∧
    (¬ Nonempty (Hom I B) → ∀ i x b, ¬ Q I vs cv i x b)

/-- A finite tree and its interpretation, including the all-singleton case. -/
theorem selection (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) : ∃ p : Plan T, CorrectGraph T.B (Query p) := by
  obtain ⟨p⟩ := plan_exists bkw (product_blocker cube block) T c
  exact ⟨p,coherent p⟩

noncomputable def padT (B : Model σ) (ss : Enumerated σ.S) (rs : Enumerated σ.R)
    (ds : ∀ i, Enumerated (B.D i)) : Template :=
  ⟨σ,Padding.padded B,Classical.choose ss,Classical.choose_spec ss,rs,
    fun i => Padding.finite (ds i),fun _ => Padding.inhabited _⟩

def Supported (I B : Model σ) := ∀ i, I.D i → Nonempty (B.D i)

def unpadQuery {ss rs ds} (p : Plan (padT B ss rs ds)) (I : Model σ)
    (vs : List (Var I)) (cv : Covers vs) (i) (x : I.D i) (a : B.D i) :=
  Supported I B ∧ Query p I vs cv i x (.old a)

theorem padded_selection (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (B : Model σ) (ss : Enumerated σ.S) (rs : Enumerated σ.R)
    (ds : ∀ i, Enumerated (B.D i)) (c : Chain B) :
    ∃ p : Plan (padT B ss rs ds), CorrectGraph B (unpadQuery p) := by
  obtain ⟨p,good⟩ := selection bkw cube block (padT B ss rs ds) (Padding.fillChain c)
  refine ⟨p,?_⟩
  intro I vs cv
  constructor
  · rintro ⟨u⟩
    have supp : Supported I B := fun i x => ⟨u.map i x⟩
    obtain ⟨w,ok⟩ := (good I vs cv).1 ⟨(Padding.includeOld B).comp u⟩
    refine ⟨Padding.recoverHom supp w,?_⟩
    intro i x b
    change (Supported I B ∧ Query p I vs cv i x (.old b)) ↔
      Padding.recover (supp i x) (w.map i x) = b
    rw [ok]
    cases w.map i x with
    | old a =>
      simp only [Padding.recover,supp,true_and]
      exact ⟨fun e => Padding.Fill.old.inj e,congrArg Padding.Fill.old⟩
    | dummy no => exact (no (supp i x)).elim
  · rintro no i x a ⟨supp,yes,_⟩
    exact yes.elim (fun w => no ⟨Padding.recoverHom supp w⟩)

open Ordinary
def coreQuery {L} {B C : Structure L} {fin live} (u : Hom C.model B.model)
    (p : Plan (C.template fin live)) (I : Model L.typed)
    (vs : List (Var I)) (cv : Covers vs) (i) (x : I.D i) (a : B.model.D i) :=
  ∃ b, Query p I vs cv i x b ∧ u.map i b = a

theorem compose_query {L} {B C : Structure L} {fin live} (u : Hom C.model B.model)
    (v : Hom B.model C.model) (p : Plan (C.template fin live)) (good : CorrectGraph C.model (Query p)) :
    CorrectGraph B.model (coreQuery u p) := by
  intro I vs cv
  constructor
  · rintro ⟨f⟩
    obtain ⟨w,eq⟩ := (good I vs cv).1 ⟨v.comp f⟩
    refine ⟨u.comp w,?_⟩
    intro i x a
    constructor
    · rintro ⟨b,hb,e⟩
      exact (congrArg (u.map i) ((eq i x b).mp hb)).trans e
    · exact fun e => ⟨_,(eq i x _).mpr rfl,e⟩
  · rintro no i x a ⟨b,⟨yes,_⟩,_⟩
    exact yes.elim (fun w => no ⟨u.comp w⟩)

theorem ordinary_selection (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    {L} (B : Structure L) (live : Nonempty B.D) (h : CoreChain B) :
    ∃ (C : Structure L) (hc : CoreOf C B) (inh : Nonempty C.D)
      (u : Hom C.model B.model) (p : Plan (C.template hc.1 inh)),
      CorrectGraph B.model (coreQuery u p) := by
  obtain ⟨C,hc,⟨c⟩⟩ := h
  obtain ⟨⟨u⟩,⟨v⟩⟩ := hc.2.2
  have inh : Nonempty C.D := live.elim (fun x => ⟨v.map () x⟩)
  obtain ⟨p,good⟩ := selection bkw cube block (C.template hc.1 inh) c
  exact ⟨C,hc,inh,u,p,compose_query u v p good⟩
end KK.Select
