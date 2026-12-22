import ConservativeCSP.Encoding
namespace ConservativeCSP
namespace Padding
variable {σ : Sig} {B I : Model σ}

/-- Add one element exactly when a sort is empty. -/
inductive Fill (X : Type)
  | old (x : X)
  | dummy (empty : ¬Nonempty X)

theorem inhabited (X : Type) : Nonempty (Fill X) := by
  by_cases h : Nonempty X
  · obtain ⟨x⟩ := h; exact ⟨.old x⟩
  · exact ⟨.dummy h⟩

theorem finite {X : Type} (e : Enumerated X) : Enumerated (Fill X) := by
  by_cases h : Nonempty X
  · apply enum_image e Fill.old
    rintro (x|bad); exact ⟨x,rfl⟩; exact (bad h).elim
  · refine ⟨[.dummy h],?_⟩; rintro (x|_) <;> first | exact (h ⟨x⟩).elim | simp

def recover {X} (h : Nonempty X) : Fill X → X
  | .old x => x
  | .dummy empty => (empty h).elim

def padded (B : Model σ) : Model σ where
  D := fun i => Fill (B.D i)
  rel := fun r xs => ∃ a : Tuple B.D r, B.rel r a ∧ ∀ j, xs j = .old (a j)

def includeOld (B : Model σ) : Hom B (padded B) :=
  ⟨fun _ => Fill.old,fun _ a h => ⟨a,h,fun _ => rfl⟩⟩

def recoverHom (supported : ∀ i, I.D i → Nonempty (B.D i)) (w : Hom I (padded B)) : Hom I B where
  map := fun i x => recover (supported i x) (w.map i x)
  pres := by
    intro r xs hx
    obtain ⟨a,ha,eq⟩ := w.pres r xs hx
    apply Eq.mp _ ha; apply congrArg (B.rel r); funext j
    exact (congrArg (recover (supported _ (xs j))) (eq j)).symm

def tri {X : Type} (f : X → X → X → X) : Fill X → Fill X → Fill X → Fill X
  | .old x, .old y, .old z => .old (f x y z)
  | x, _, _ => x

theorem padded_pairs (pairs : PairCondition B) : PairCondition (padded B) := by
  intro i a b ne
  cases a with
  | dummy h =>
    cases b with
    | old x => exact (h ⟨x⟩).elim
    | dummy => exact (ne rfl).elim
  | old a =>
    cases b with
    | dummy h => exact (h ⟨a⟩).elim
    | old b =>
      obtain ⟨f,fp,fc,tab⟩ := pairs i a b (fun e => ne (congrArg Fill.old e))
      let g : Tri (padded B) := fun j => tri (f j)
      have tp : TP g := by
        intro r x y z hx hy hz
        obtain ⟨a,ha,ea⟩ := hx; obtain ⟨b,hb,eb⟩ := hy; obtain ⟨c,hc,ec⟩ := hz
        refine ⟨_,fp r a b c ha hb hc,?_⟩
        intro j; change tri _ _ _ _ = _; rw [ea,eb,ec]; rfl
      have tc : TC g := by
        intro j x y z
        cases x <;> cases y <;> cases z <;> first | exact .inl rfl | skip
        rename_i x y z
        rcases fc j x y z with h|h|h
        · exact .inl (congrArg Fill.old h)
        · exact .inr (.inl (congrArg Fill.old h))
        · exact .inr (.inr (congrArg Fill.old h))
      have transfer (m) (tab : Table a b f m) : Table (B:=padded B) (i:=i) (Fill.old a) (Fill.old b) g m := by
        have bit (p : Bool) : chooseBit p (.old a : Fill _) (.old b) = .old (chooseBit p a b) := by cases p <;> rfl
        intro u v w; rw [bit,bit,bit,bit]; exact congrArg Fill.old (tab u v w)
      exact ⟨g,tp,tc,tab.imp (transfer _) (fun h => h.imp (transfer _) (transfer _))⟩

def isolated (σ : Sig) (s : σ.S) : Model σ := ⟨fun i => PLift (i=s),fun _ _ => False⟩
def root (s : σ.S) : Var (isolated σ s) := ⟨s,⟨rfl⟩⟩
theorem only_root (s : σ.S) (v : Var (isolated σ s)) : v=root s := by rcases v with ⟨_,⟨rfl⟩⟩; rfl

theorem one_bag (s : σ.S) {k : Nat} (pos : 1≤k) : Nonempty (PathDecomp (isolated σ s) k) :=
  ⟨⟨1,by decide,fun _ => [root s],fun _ _ => pos,
    fun v => ⟨0,by decide,by simp [only_root s v]⟩,fun _ _ _ _ _ _ _ h _ => h,fun _ _ h => h.elim⟩⟩

/-- A variable in an empty target sort gives a one-vertex obstruction.
For the remaining inputs the old and padded homomorphism problems agree. -/
theorem remove_padding (d : PathwidthDuality (padded B)) : PathwidthDuality B := by
  classical
  obtain ⟨k,hd⟩ := d; refine ⟨k+1,?_⟩
  intro I ei no
  by_cases bad : ∃ (s : σ.S), Nonempty (I.D s) ∧ ¬ Nonempty (B.D s)
  · obtain ⟨s,⟨x⟩,empty⟩ := bad
    exact ⟨isolated σ s,⟨[root s],fun v => by simp [only_root s v]⟩,one_bag s (by omega),
      ⟨⟨fun _ v => v.down.symm ▸ x,fun _ _ h => h.elim⟩⟩,
      fun ⟨w⟩ => empty ⟨w.map s ⟨rfl⟩⟩⟩
  · have support (i) (x : I.D i) : Nonempty (B.D i) :=
      Classical.byContradiction (fun h => bad ⟨i,⟨x⟩,h⟩)
    obtain ⟨P,ep,⟨path⟩,e,fail⟩ := hd I ei (fun ⟨w⟩ => no ⟨recoverHom support w⟩)
    exact ⟨P,ep,⟨{path with small := fun t h => Nat.le_trans (path.small t h) (Nat.le_succ k)}⟩,e,
      fun ⟨w⟩ => fail ⟨(includeOld B).comp w⟩⟩
end Padding

/-- Theorem th:typedpair including empty sorts and nullary relations. The conservativity
part of the pair witnesses follows from named unary relations in the manuscript. -/
theorem many_sorted_pathwidth (bkw : OneSortedNU) {σ : Sig} (B : Model σ)
    (ss : Enumerated σ.S) (rs : Enumerated σ.R) (ds : ∀ i, Enumerated (B.D i))
    (pairs : PairCondition B) : PathwidthDuality B := by
  let T : Template := ⟨σ,Padding.padded B,listing ss,covers ss,rs,fun i => Padding.finite (ds i),fun i => Padding.inhabited _⟩
  exact Padding.remove_padding (conservative_pathwidth bkw T (Padding.padded_pairs pairs))
end ConservativeCSP
