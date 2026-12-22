module
public import KK.Monoid
@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ} {P : Pointed B}
def Based (P : Pointed B) (t : Bin B) := BP t ∧ ∀ i, t i (P.z i) (P.z i) = P.z i
def lhs (P : Pointed B) (t : Bin B) : Unary B := fun i x => t i x (P.z i)
def rhs (P : Pointed B) (t : Bin B) : Unary B := fun i x => t i (P.z i) x
def diagonal (t : Bin B) : Unary B := fun i x => t i x x
def Law (P : Pointed B) (t : Bin B) :=
  Reflect P (diagonal t) ↔ Reflect P (lhs P t) ∨ Reflect P (rhs P t)

theorem broken (m : Two P) (c : Chain B) : ∃ t : Bin B, Based P t ∧ ¬Law P t := by
  classical
  let t (j : Nat) : Bin B := fun i x y => c.d j i x y (P.z i)
  have ht (j) : Based P (t j) :=
    ⟨fun r x y hx hy => c.poly j r x y _ hx hy (P.constant r x hx),fun i => c.idem j i _⟩
  apply Classical.byContradiction
  intro no
  have law (j) : Law P (t j) := Classical.byContradiction (fun h => no ⟨t j,ht j,h⟩)
  have stay (j) (hj : j ≤ c.n) : Reflect P (diagonal (t j)) := by
    induction j with
    | zero =>
      intro i x hx
      exact (c.first i x x (P.z i)).symm.trans hx
    | succ j ih =>
      have lt : j < c.n := hj
      have prev := ih (by omega)
      by_cases e : j % 2 = 0
      · have l : lhs P (t j) = lhs P (t (j+1)) :=
          funext fun i => funext fun x => (c.even j lt e i x (P.z i)).1
        have r : rhs P (t j) = rhs P (t (j+1)) :=
          funext fun i => funext fun x => (c.even j lt e i (P.z i) x).2
        apply (law (j+1)).mpr
        rw [← l,← r]
        exact (law j).mp prev
      · have eq : diagonal (t j) = diagonal (t (j+1)) :=
          funext fun i => funext fun x => c.odd j lt (by omega) i x (P.z i)
        rwa [← eq]
  obtain ⟨i,x,nx⟩ := m.nontrivial
  exact nx (stay c.n (Nat.le_refl _) i x (c.last i x x _))

/-- The two axes through the tag are absorbing. -/
def Meet (P : Pointed B) (s : Bin B) := BP s ∧ Diag s ∧
  (∀ i x, s i (P.z i) x = P.z i) ∧ ∀ i x, s i x (P.z i) = P.z i
def HasMeet (P : Pointed B) := ∃ s, Meet P s

/-- Iterate in one argument. This kills the corresponding nonunit and
retains every zero of the opposite axis. -/
theorem clearSide (m : Two P) {t : Bin B} (hp : BP t) (hd : Diag t)
    (nr : ¬Reflect P (rhs P t)) :
    ∃ h : Bin B, BP h ∧ Diag h ∧ (∀ i x, h i (P.z i) x = P.z i) ∧
      ∀ i x, t i x (P.z i) = P.z i → h i x (P.z i) = P.z i := by
  have fr : Fix P (rhs P t) := ⟨fun r x hx => hp r _ x (P.constant r x hx) hx,fun i => hd i _⟩
  obtain ⟨n,_,kill⟩ := vanishes m fr nr
  have ph := powB_prop hp hd n
  refine ⟨powB t n,ph.1,ph.2,?_,?_⟩
  · intro i x
    have e (k) : powB t k i (P.z i) x = it (rhs P t) k i x := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (t i (P.z i)) ih
    exact (e n).trans (kill i x)
  · intro i x h
    exact it_fixed (rows t) (i:=⟨i,x⟩) (x:=P.z i) h n

/-- lem:binary. Iterating first in the second, then in the first
argument gives a binary meet rather than an operation of growing arity. -/
theorem balanced (m : Two P) {t : Bin B} (hp : BP t) (hd : Diag t)
    (nl : ¬Reflect P (lhs P t)) (nr : ¬Reflect P (rhs P t)) : HasMeet P := by
  obtain ⟨h,ph,dh,z,keep⟩ := clearSide m hp hd nr
  have bad : ¬Reflect P (rhs P (rev h)) := fun good =>
    nl fun i x hx => good i x (keep i x hx)
  obtain ⟨s,ps,ds,left,right⟩ := clearSide (t:=rev h) m
    (fun r x y hx hy => ph r y x hy hx) dh bad
  exact ⟨s,ps,ds,left,fun i x => right i x (z i x)⟩

theorem normalize_meet (m : Two P) {t : Bin B} (h : Based P t)
    (d : Reflect P (diagonal t)) (nl : ¬Reflect P (lhs P t)) (nr : ¬Reflect P (rhs P t)) :
    HasMeet P := by
  have fd : Fix P (diagonal t) := ⟨fun r x hx => h.1 r x x hx hx,h.2⟩
  obtain ⟨w,fw,inv⟩ := inverse m fd d
  exact balanced (t:=fun i x y => w i (t i x y)) m
    (fun r x y hx hy => fw.1 r _ (h.1 r x y hx hy)) inv
    (bad_after fw (v:=lhs P t) nl) (bad_after fw (v:=rhs P t) nr)

theorem cancel_case (J : JoinAt P) (m : Two P) {t : Bin B} (h : Based P t) (unit : Reflect P (lhs P t))
    (bad : ¬Reflect P (diagonal t)) : HasMeet P := by
  have fl : Fix P (lhs P t) := ⟨fun r x hx => h.1 r x _ hx (P.constant r x hx),h.2⟩
  obtain ⟨w,fw,inv⟩ := inverse m fl unit
  let v : Bin B := fun i x y => w i (t i x y)
  have vp : BP v := fun r x y hx hy => fw.1 r _ (h.1 r x y hx hy)
  have vl (i x) : v i x (P.z i) = x := inv _ _
  let g := diagonal v
  have fg : Fix P g := ⟨fun r x hx => vp r x x hx hx,fun i => vl i _⟩
  have bg : ¬Reflect P g := bad_after fw (v:=diagonal t) bad
  obtain ⟨n,_,kill⟩ := vanishes m fg bg
  have iter (k) : ∃ W : Bin B, BP W ∧ (∀ i x, W i x (P.z i) = x) ∧
      ∀ i x, W i x x = it g k i x := by
    induction k with
    | zero => exact ⟨fun _ x _ => x,fun _ _ _ hx _ => hx,fun _ _ => rfl,fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨W,p,l,d⟩ := ih
      refine ⟨fun i x y => v i (W i x y) (it g k i y),
        fun r x y hx hy => vp r _ _ (p r x y hx hy) ((fixed_pow fg k).1 r _ hy),?_,?_⟩
      · intro i x; simp only [l,(fixed_pow fg k).2,vl]
      · intro i x; simp only [d]; rfl
  obtain ⟨W,p,l,d⟩ := iter n
  let u : Bin B := fun i x y => W i (J.join i x y) y
  have up : BP u := fun r x y hx hy => p r _ y (J.poly r x y hx hy) hy
  have l' (i x) : u i x (P.z i) = x := by unfold u; rw [J.right,l]
  have r' (i y) : u i (P.z i) y = P.z i := by unfold u; rw [J.left,d,kill]
  have e (i x) : u i x x = P.z i := by unfold u; rw [J.idem,d,kill]
  exact ⟨fun i x y => u i x (u i x y),
    fun r xs ys hx hy => up r _ _ hx (up r xs ys hx hy),
    fun i x => by simp only [e,l'],fun i x => r' i _,fun i x => by simp only [l',e]⟩

theorem meet_exists (J : JoinAt P) (m : Two P) (c : Chain B) : HasMeet P := by
  classical
  obtain ⟨t,h,no⟩ := broken m c
  by_cases d : Reflect P (diagonal t)
  · have none : ¬(Reflect P (lhs P t) ∨ Reflect P (rhs P t)) :=
      fun ok => no ⟨fun _ => ok,fun _ => d⟩
    exact normalize_meet m h d (fun u => none (.inl u)) (fun u => none (.inr u))
  · have someSide : Reflect P (lhs P t) ∨ Reflect P (rhs P t) :=
      Classical.byContradiction fun n => no ⟨fun h => (d h).elim,fun h => (n h).elim⟩
    rcases someSide with ok | ok
    · exact cancel_case J m h ok d
    · exact cancel_case (t:=rev t) J m ⟨fun r x y hx hy => h.1 r y x hy hx,h.2⟩ ok d
end KK
