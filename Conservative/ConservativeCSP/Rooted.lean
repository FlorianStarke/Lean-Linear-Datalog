import ConservativeCSP.Tapes
import ConservativeCSP.Arrows
namespace ConservativeCSP
variable {σ : Sig} {I B : Model σ}

/-- A fresh unary input fact is present at exactly the two pinned copies. -/
inductive Pin (I B : Model σ) (s : σ.S) (x : I.D s) (c d : B.D s) :
    (i : σ.S) → I.D i → B.D i → (B.D i → Prop) → Prop where
  | left : Pin I B s x c d s x c (· = d)
  | right : Pin I B s x c d s x d (· = d)

def pinned (B I : Model σ) (s) (x : I.D s) (c d : B.D s) : Model (liftSig B) where
  D := (liftInput B I).D
  rel | .tag r _ _, a => I.rel r a
      | .unary i e L, a => Pin I B s x c d i (a (0 : Fin 1)) e L

abbrev PinSol (q : Bin B) (s) (c d : B.D s) (x : I.D s) :=
  Hom (pinned B I s x c d) (liftTarget q)

def unpin {s} {x : I.D s} {c d : B.D s} {q : Bin B} (h : PinSol q s c d x) : Step I B q :=
  Step.ofHom {
    map := h.map
    pres := by
      intro r a ha; cases r with
      | tag r e he => exact h.pres (.tag r e he) a ha
      | unary => exact False.elim ha }

theorem collision {s} {x : I.D s} {c d : B.D s} {q : Bin B} (h : PinSol q s c d x) :
    (unpin h).map s x c = d ∧ (unpin h).map s x d = d :=
  ⟨h.pres (.unary s c (· = d)) (fun _ => x) .left,
   h.pres (.unary s d (· = d)) (fun _ => x) .right⟩

theorem enum_sigma {S : Type} {D : S → Type} (eS : Enumerated S) (eD : ∀ i, Enumerated (D i)) :
    Enumerated (Sigma D) := by
  classical
  obtain ⟨ss,hs⟩ := eS
  let vals (i : S) := Classical.choose (eD i)
  refine ⟨ss.flatMap (fun i => (vals i).map (Sigma.mk i)),?_⟩
  rintro ⟨i,x⟩
  exact List.mem_flatMap.mpr ⟨i,hs i,List.mem_map.mpr ⟨x,Classical.choose_spec (eD i) x,rfl⟩⟩

theorem enum_lift {s} {x : I.D s} {c d : B.D s} (ei : Enumerated (Var I))
    (eb : ∀ i, Enumerated (B.D i)) : Enumerated (Var (pinned B I s x c d)) := by
  classical
  obtain ⟨vs,h⟩ := ei
  refine ⟨vs.flatMap (fun v => (Classical.choose (eb v.1)).map
    (fun b => (⟨⟨v.1,b⟩,v.2⟩ : Var (pinned B I s x c d)))),?_⟩
  rintro ⟨⟨i,b⟩,x⟩
  exact List.mem_flatMap.mpr ⟨⟨i,x⟩,h _,List.mem_map.mpr ⟨b,Classical.choose_spec (eb i) b,rfl⟩⟩

def forgetVar {s} {x : I.D s} {c d : B.D s} (v : Var (pinned B I s x c d)) : Var I :=
  ⟨v.1.1,v.2⟩

theorem pin_respected {q : Bin B} (qc : BC q) {s} {x : I.D s} {c d : B.D s}
    (ar : Arrow q s c d) (a : Assignment I B) (ad : a s x = d) {i y e L}
    (p : Pin I B s x c d i y e L) : L (q i e (a i y)) := by
  cases p with
  | left => change q s c (a s x) = d; rw [ad,ar.2]
  | right => change q s d (a s x) = d; rw [ad,diag qc]

/-- Lemma lem:root. Project a failing path test and keep the distinguished variable
live in every bag. The bag size increases by at most one. -/
noncomputable def rootedTest {q : Bin B} (qp : BP q) (qc : BC q) {s}
    {c d : B.D s} (arrow : Arrow q s c d) (x : I.D s) {j}
    (du : Dual (liftTarget q) j) (ei : Enumerated (Var I)) (eb : ∀ i, Enumerated (B.D i))
    (bad : ¬ Nonempty (PinSol q s c d x)) : Guard I B j ⟨s,x⟩ (fun f => f s x ≠ d) := by
  classical
  let J := pinned B I s x c d
  have nope : ¬ Passes J (liftTarget q) j := fun h => bad (du J (enum_lift ei eb) h)
  have ex : ∃ t : Tape (Var J), t.bound j ∧ ¬ ∃ f g, Runs J (liftTarget q) t f g := by
    apply Classical.byContradiction
    intro h; apply nope; intro t ht; exact Classical.byContradiction (fun n => h ⟨t,ht,n⟩)
  let t := Classical.choose ex
  obtain ⟨small,fail⟩ := Classical.choose_spec ex
  let F (l : List (Var J)) : Tape (Var I) := .bag (⟨s,x⟩ :: l.map forgetVar)
  let proj (a : Assignment I B) : Assignment J (liftTarget q) :=
    fun p y => ⟨q p.1 p.2 (a p.1 y),a p.1 y,rfl⟩
  let raw (l : List (Var J)) := l.map (forgetVar (s:=s) (x:=x) (c:=c) (d:=d))
  refine ⟨t.bags raw,Tape.bound_subst small (fun l h => by change (l.map _).length ≤ _; simpa using h),?_⟩
  intro f g run fd
  have compose (u : Tape (Var J)) : (u.bags raw).bags (fun b => ⟨s,x⟩::b) = u.subst F := by
    induction u with
    | bag => rfl
    | seq u v hu hv =>
      change Tape.seq ((u.bags raw).bags (fun b => ⟨s,x⟩::b)) ((v.bags raw).bags (fun b => ⟨s,x⟩::b)) = Tape.seq (u.subst F) (v.subst F)
      rw [hu,hv]
  rw [compose] at run
  apply fail
  refine ⟨proj f,proj g, (Tape.transportInv F proj (fun f => f s x = d) ?_ t run fd).2⟩
  intro l a b h ad
  obtain ⟨loc,eq⟩ := h
  refine ⟨(eq s x (.head _)).symm.trans ad,?_,?_⟩
  · intro r ts ht inside
    cases r with
    | tag r e he =>
      apply qp r e _ he
      apply loc r ts ht
      intro k
      exact .tail _ (List.mem_map.mpr ⟨_,inside k,rfl⟩)
    | unary i e L =>
      exact pin_respected qc arrow a ad ht
  · intro p y hy; apply Subtype.ext
    have e := eq p.1 y (.tail _ (List.mem_map.mpr ⟨⟨p,y⟩,hy,rfl⟩))
    exact congrArg (q p.1 p.2) e

end ConservativeCSP
