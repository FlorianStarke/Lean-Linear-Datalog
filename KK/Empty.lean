module
public import KK.Consequence

@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- A nonempty input needs only a singleton witness against an empty
target. When the input is empty, the single empty bag covers every fact. -/
theorem empty_pathwidth (empty : ∀ i, ¬ Nonempty (B.D i)) : PathwidthDuality B := by
  classical
  refine ⟨1,?_⟩
  intro I ei no
  by_cases hv : Nonempty (Var I)
  · obtain ⟨v⟩ := hv
    let P : Model σ := ⟨fun i => {x : I.D i // (⟨i,x⟩ : Var I) = v},fun _ _ => False⟩
    let w : Var P := ⟨v.1,⟨v.2,rfl⟩⟩
    have all (u : Var P) : u ∈ [w] := by
      rcases u with ⟨i,⟨x,e⟩⟩
      subst v
      exact List.mem_singleton.mpr rfl
    refine ⟨P,⟨[w],all⟩,⟨⟨1,by decide,fun _ => [w],fun _ _ => Nat.le_refl _,
      fun u => ⟨0,by decide,all u⟩,fun u _ _ _ _ _ _ _ _ => all u,?_⟩⟩,
      ⟨⟨fun _ a => a.val,fun _ _ h => False.elim h⟩⟩,fun ⟨h⟩ => empty _ ⟨h.map w.1 w.2⟩⟩
    exact fun _ _ h => False.elim h
  · have absurdVar (u : Var I) : False := hv ⟨u⟩
    exact ⟨I,ei,⟨⟨1,by decide,fun _ => [],fun _ _ => Nat.zero_le _,
      fun v => (absurdVar v).elim,fun v => (absurdVar v).elim,
      fun r x _ => ⟨0,by decide,fun j => (absurdVar ⟨_,x j⟩).elim⟩⟩⟩,
      ⟨⟨fun _ x => x,fun _ _ h => h⟩⟩,no⟩

theorem empty_search (empty : ∀ i, ¬ Nonempty (B.D i)) : Search.Decides B := by
  classical
  refine ⟨1,fun I _ => ⟨?_,?_⟩⟩
  · rintro ⟨s,h,none⟩ ⟨w⟩
    exact none _ (Search.sound w h)
  · intro no
    let s := Search.start I B 1
    by_cases hv : Nonempty (Var I)
    · obtain ⟨v⟩ := hv
      exact ⟨Search.advance s [v] (Nat.le_refl 1),.move .startHere _ _,
        fun b _ => empty _ ⟨b v List.mem_cons_self⟩⟩
    · refine ⟨Search.advance s [] (Nat.zero_le 1),.move .startHere _ _,?_⟩
      intro b h
      have inside (v : Var I) : v ∈ ([] : List (Var I)) := (hv ⟨v⟩).elim
      exact no ⟨⟨fun i x => b ⟨i,x⟩ (inside _),fun r x hx =>
        h.1 r x hx (fun j => inside ⟨_,x j⟩)⟩⟩

namespace Ordinary
variable {L : Lang}

abbrev EmptyArgs (L : Lang) := (r : L.R) × (Fin (L.ar r) → Fin 0)
def forbidden (B : Structure L) (a : EmptyArgs L) := ¬ B.rel a.1 (Fin.elim0 ∘ a.2)

theorem enum_forbidden (B : Structure L) (e : Finite B) :
    Enumerated {a // forbidden B a} :=
  enum_sub (enum_sigma e.2 (fun r =>
    enum_pi (L.ar r) (fun _ => Fin 0) (fun _ => ⟨[],fun j => Fin.elim0 j⟩))) _

abbrev zeroAr : Fin 1 → Nat := fun _ => 0
def goal0 (X : Type) : IDB zeroAr X := ⟨0,Fin.elim0⟩
def nonemptyRule (L : Lang) : Rule L zeroAr :=
  ⟨1,goal0 _,[.eq 0 0],none,fun j => Fin.elim0 j⟩
def factRule (B : Structure L) (a : {a // forbidden B a}) : Rule L zeroAr :=
  ⟨0,goal0 _,[.rel a.val.1 a.val.2],none,fun j => Fin.elim0 j⟩

def zeroProgram (B : Structure L) (bad : List {a // forbidden B a}) : Program L :=
  ⟨1,zeroAr,0,rfl,nonemptyRule L :: bad.map (factRule B)⟩

theorem goal_unique {X : Type} (a : IDB zeroAr X) : a = goal0 X := by
  rcases a with ⟨j,f⟩
  have hj : j = 0 := Fin.ext (by omega)
  subst j
  have eq : f = (Fin.elim0 : Fin 0 → X) := funext (fun x => Fin.elim0 x)
  rw [eq]
  rfl

theorem last_rule {P : Program L} {I : Structure L} {z : IDB P.ar I.D} (h : Derives P I z) :
    ∃ r ∈ P.rules, ∃ v : Fin r.vars → I.D, ∀ b∈r.body, b.holds I v := by
  cases h with
  | rule r mem v facts _ => exact ⟨r,mem,v,facts⟩

/-- An empty-domain target needs one rule testing whether the instance
has an element and one ground rule for each forbidden nullary fact. -/
theorem empty_datalog (B : Structure L) (e : Finite B) (empty : ¬ Nonempty B.D) :
    LinearDatalog B := by
  classical
  let bad := listing (enum_forbidden B e)
  let P := zeroProgram B bad
  refine ⟨P,?_⟩
  intro I _
  suffices ∀ z : IDB zeroAr I.D, Derives P I z ↔ ¬ Nonempty (Hom I.model B.model) from this _
  intro z
  constructor
  · rintro d ⟨w⟩
    obtain ⟨r,mem,v,facts⟩ := last_rule (P:=P) (I:=I) d
    change r ∈ nonemptyRule L :: bad.map (factRule B) at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact empty ⟨w.map () (v (0 : Fin 1))⟩
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      have fact : I.rel a.val.1 (v ∘ a.val.2) := facts _ List.mem_cons_self
      have out := w.pres a.val.1 (v ∘ a.val.2) fact
      apply a.property
      have eq : (Fin.elim0 ∘ a.val.2 : Fin (L.ar a.val.1) → B.D) =
          (fun j => w.map () (v (a.val.2 j))) := funext fun j => Fin.elim0 (a.val.2 j)
      unfold forbidden
      rw [eq]
      exact out
  · intro no
    have fire (r : Rule L zeroAr) (mem : r ∈ P.rules) (v : Fin r.vars → I.D)
        (facts : ∀ b∈r.body, b.holds I v) (none : r.previous = Option.none) :
        Derives P I z := by
      have eq : z = r.head.map v := (goal_unique z).trans (goal_unique _).symm
      rw [eq]
      have none' : ∀ prior, r.previous = some prior → Derives P I (prior.map v) := by
        intro prior h
        rw [none] at h
        contradiction
      exact Derives.rule (P:=P) (I:=I) r mem v facts none'
    by_cases h : Nonempty I.D
    · obtain ⟨x⟩ := h
      apply fire (nonemptyRule L) List.mem_cons_self (fun _ => x) _ rfl
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact rfl
    · let f : I.D → Fin 0 := fun x => (h ⟨x⟩).elim
      apply Classical.byContradiction
      intro noGoal
      apply no
      refine ⟨⟨fun _ x => Fin.elim0 (f x),?_⟩⟩
      intro r x hx
      apply Classical.byContradiction
      intro absent
      let a : {a // forbidden B a} := ⟨⟨r,fun j => f (x j)⟩,absent⟩
      apply noGoal
      apply fire (factRule B a) (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a,covers (enum_forbidden B e) a,rfl⟩)) Fin.elim0 _ rfl
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      change I.rel r (fun j => Fin.elim0 (f (x j)))
      rw [show (fun j => Fin.elim0 (f (x j)) : Fin (L.ar r) → I.D) = x from
        funext (fun j => Fin.elim0 (f (x j)))]
      exact hx
end Ordinary
end KK
