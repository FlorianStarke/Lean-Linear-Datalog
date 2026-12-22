module
public import KK.Selection
/-! The finite monoid argument. A unary map is a unit exactly when it
reflects the distinguished point, under the two-idempotent hypothesis.
A directed path of nonunits cannot repeat a nonzero value. -/
@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

/-- A point in each sort. -/
structure Pointed (B : Model σ) where
  z : Carrier B
  constant : ∀ r x, B.rel r x → B.rel r (fun j => z (σ.ty r j))

structure JoinAt (P : Pointed B) where
  join : Bin B
  poly : BP join
  idem : Diag join
  left : ∀ i x, join i (P.z i) x = x
  right : ∀ i x, join i x (P.z i) = x

abbrev Unary (B : Model σ) := Endo B.D
def Fix (P : Pointed B) (v : Unary B) :=
  (∀ r x, B.rel r x → B.rel r (fun j => v _ (x j))) ∧ ∀ i, v i (P.z i) = P.z i
def Reflect (P : Pointed B) (v : Unary B) :=
  ∀ i x, v i x = P.z i → x = P.z i
def MinimalPoint (P : Pointed B) := ∀ v : Unary B, Fix P v →
  (∀ i x, v i (v i x) = v i x) →
  (∀ i x, v i x = P.z i) ∨ ∀ i x, v i x = x

variable {P : Pointed B} {u v : Unary B}
theorem fixed_pow (h : Fix P v) (n) : Fix P (it v n) := by
  induction n with
  | zero => exact ⟨fun _ _ h => h,fun _ => rfl⟩
  | succ n ih =>
    exact ⟨fun r x hx => h.1 r _ (ih.1 r _ hx),fun i => (congrArg (v i) (ih.2 i)).trans (h.2 i)⟩

theorem bad_after (hu : Fix P u) (hv : ¬ Reflect P v) :
    ¬ Reflect P (fun i x => u i (v i x)) :=
  fun h => hv fun i x hx => h i x ((congrArg (u i) hx).trans (hu.2 i))

structure Two (P : Pointed B) : Prop where
  es : Enumerated σ.S
  ds : ∀ i, Enumerated (B.D i)
  nontrivial : ∃ i x, x ≠ P.z i
  minimal : MinimalPoint P

theorem vanishes (m : Two P) (h : Fix P v) (bad : ¬ Reflect P v) :
    ∃ n, 0 < n ∧ ∀ i x, it v n i x = P.z i := by
  obtain ⟨n,pos,stable⟩ := stable_power m.es m.ds v
  rcases m.minimal _ (fixed_pow h n) stable with z | e
  · exact ⟨n,pos,z⟩
  · exfalso; apply bad
    intro i x hx
    cases n with
    | zero => omega
    | succ k =>
      have eq := e i x
      rw [it_add v k 1] at eq
      change it v k i (v i x) = x at eq
      rw [hx,(fixed_pow h k).2] at eq
      exact eq.symm

theorem inverse (m : Two P) (h : Fix P v) (ok : Reflect P v) :
    ∃ w : Unary B, Fix P w ∧ ∀ i x, w i (v i x) = x := by
  obtain ⟨n,pos,stable⟩ := stable_power m.es m.ds v
  rcases m.minimal _ (fixed_pow h n) stable with z | e
  · obtain ⟨i,x,ne⟩ := m.nontrivial
    have ref (k) : it v k i x = P.z i → x = P.z i := by
      induction k with
      | zero => exact id
      | succ k ih => exact fun eq => ih (ok i _ eq)
    exact (ne (ref n (z i x))).elim
  · cases n with
    | zero => omega
    | succ k =>
      refine ⟨it v k,fixed_pow h k,fun i x => ?_⟩
      have eq := e i x
      rw [it_add v k 1] at eq
      exact eq

def Reach (P : Pointed B) (i) (x y : B.D i) :=
  ∃ v : Unary B, Fix P v ∧ ¬ Reflect P v ∧ v i x = y
theorem reach_trans {i} {x y z : B.D i} (a : Reach P i x y) (b : Reach P i y z) :
    Reach P i x z := by
  obtain ⟨f,hf,nf,rfl⟩ := a
  obtain ⟨g,hg,_,rfl⟩ := b
  exact ⟨fun i x => g i (f i x),⟨fun r x hx => hg.1 r _ (hf.1 r x hx),
    fun i => (congrArg (g i) (hf.2 i)).trans (hg.2 i)⟩,bad_after hg nf,rfl⟩

theorem reach_irrefl (m : Two P) {i} {x : B.D i} (h : Reach P i x x) : x = P.z i := by
  obtain ⟨f,hf,nf,fx⟩ := h
  obtain ⟨n,_,kill⟩ := vanishes m hf nf
  exact (it_fixed f fx n).symm.trans (kill i x)

noncomputable def height (m : Two P) (i) (x : B.D i) : Nat := by
  classical
  exact ((listing (m.ds i)).filter (fun y => decide (Reach P i x y))).length

theorem height_le (m : Two P) (i) (x : B.D i) : height m i x ≤ (listing (m.ds i)).length :=
  List.length_filter_le _ _

theorem descent (m : Two P) {i} {x y : B.D i} (step : Reach P i x y)
    (hy : y ≠ P.z i) : height m i y < height m i x := by
  classical
  let l := listing (m.ds i)
  let p (z t : B.D i) := decide (Reach P i z t)
  have eq : (l.filter (p x)).filter (p y) = l.filter (p y) := by
    rw [List.filter_filter]
    congr 1; funext t
    by_cases h : Reach P i y t
    · simp [p,h,reach_trans step h]
    · simp [p,h]
  have lt : ((l.filter (p x)).filter (p y)).length < (l.filter (p x)).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨y,List.mem_filter.mpr ⟨covers _ _,by simpa [p] using step⟩,?_⟩
    have n : ¬ Reach P i y y := fun h => hy (reach_irrefl m h)
    simp [p,n]
  rw [eq] at lt
  exact lt
end KK
