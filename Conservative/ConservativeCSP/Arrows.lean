import ConservativeCSP.Relations
namespace ConservativeCSP
variable {σ : Sig} {B : Model σ}

abbrev Tri (B : Model σ) := ∀ i, B.D i → B.D i → B.D i → B.D i
def TP (t : Tri B) : Prop := ∀ r x y z, B.rel r x → B.rel r y → B.rel r z →
  B.rel r (fun j => t _ (x j) (y j) (z j))
def TC (t : Tri B) : Prop := ∀ i a b c, t i a b c = a ∨ t i a b c = b ∨ t i a b c = c

def Arrow (q : Bin B) (i) (a b : B.D i) := a ≠ b ∧ q i a b = b
def Contained (f g : Bin B) := ∀ i a b, Arrow f i a b → Arrow g i a b
def Moves (q : Bin B) := ∃ i a b, Arrow q i a b
def Minimal (q : Bin B) := ∀ h : Bin B, BP h → BC h → Moves h → Contained h q → Contained q h
def Asym (q : Bin B) := ∀ i a b, Arrow q i a b → ¬ Arrow q i b a

theorem diag {q : Bin B} (h : BC q) (i) (a : B.D i) : q i a a = a := (h i a a).elim id id

def cap (f g : Bin B) : Bin B := fun i x y => f i x (g i x y)
theorem cap_pres {f g : Bin B} (fP : BP f) (gP : BP g) : BP (cap f g) :=
  fun r x y hx hy => fP r x _ hx (gP r x y hx hy)

theorem cap_cons {f g : Bin B} (fc : BC f) (gc : BC g) : BC (cap f g) := by
  intro i x y; unfold cap; have := fc i x (g i x y); have := gc i x y; grind

theorem cap_arrow {f g : Bin B} (fc : BC f) (gc : BC g) (i) (a b : B.D i) :
    Arrow (cap f g) i a b ↔ Arrow f i a b ∧ Arrow g i a b := by
  unfold Arrow cap
  rcases gc i a b with h | h <;> simp [h,diag fc] <;> grind

def rev (f : Bin B) : Bin B := fun i x y => f i y x
theorem rev_arrow {f : Bin B} (fc : BC f) {i} {a b : B.D i} (ne : a ≠ b) :
    Arrow (rev f) i a b ↔ ¬ Arrow f i b a := by
  unfold Arrow rev
  have := fc i b a
  grind

theorem asymmetricPart {f : Bin B} (fc : BC f) : Asym (cap f (rev f)) := by
  have rc : BC (rev f) := fun i a b => (fc i b a).symm
  intro i a b h k
  obtain ⟨_,hr⟩ := (cap_arrow fc rc i a b).1 h
  exact ((rev_arrow fc h.1).1 hr) ((cap_arrow fc rc i b a).1 k).1

theorem common_minor {q h : Bin B} (qc : BC q) (hc : BC h) (qp : BP q) (hp : BP h)
    (qm : Minimal q) {i j} {a b : B.D i} {c d : B.D j}
    (m : Arrow q i a b) (n : Arrow q j c d) :
    h i a b = b ↔ h j c d = d := by
  have prop {i j} {a b : B.D i} {c d : B.D j} (m : Arrow q i a b)
      (n : Arrow q j c d) (v : h i a b = b) : h j c d = d := by
    have capMoves : Moves (cap q h) :=
      ⟨i,a,b,(cap_arrow qc hc i a b).2 ⟨m,m.1,v⟩⟩
    have sub : Contained (cap q h) q := fun i a b t => ((cap_arrow qc hc i a b).1 t).1
    exact ((cap_arrow qc hc j c d).1 (qm _ (cap_pres qp hp) (cap_cons qc hc) capMoves sub j c d n)).2.2
  exact ⟨prop m n,prop n m⟩

def chooseBit (b : Bool) (x y : α) := if b then y else x
def minor (t : Tri B) (u v w : Bool) : Bin B := fun i x y =>
  t i (chooseBit u x y) (chooseBit v x y) (chooseBit w x y)
theorem minor_pres {t : Tri B} (h : TP t) (u v w) : BP (minor t u v w) := by
  intro r x y hx hy
  cases u <;> cases v <;> cases w <;> apply h <;> assumption
theorem minor_cons {t : Tri B} (h : TC t) (u v w) : BC (minor t u v w) := by
  intro i x y; unfold minor
  cases u <;> cases v <;> cases w <;> simp only [chooseBit,if_true,if_false,Bool.false_eq_true] <;>
    grind [TC]

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)
def blocker (a b c : Bool) := a || (b && c)
def dual (a b c : Bool) := a && (b || c)
def Table {i} (a b : B.D i) (t : Tri B) (g : Bool → Bool → Bool → Bool) :=
  ∀ x y z, t i (chooseBit x a b) (chooseBit y a b) (chooseBit z a b) = chooseBit (g x y z) a b
def PairCondition (B : Model σ) := ∀ i (a b : B.D i), a ≠ b →
  ∃ t : Tri B, TP t ∧ TC t ∧ (Table a b t maj ∨ Table a b t blocker ∨ Table a b t dual)
def PointEq (t : Tri B) (i) (a b : B.D i) :=
  t i a a b = a ∧ t i a b a = a ∧ t i a b b = b

theorem synchronize {q : Bin B} (qc : BC q) (qp : BP q) (qm : Minimal q)
    {t : Tri B} (tc : TC t) (tp : TP t) {i j} {a b : B.D i} {c d : B.D j}
    (m : Arrow q i a b) (n : Arrow q j c d) (ht : PointEq t i a b) : PointEq t j c d := by
  have h (x y z : Bool) := common_minor qc (minor_cons tc x y z) qp (minor_pres tp x y z) qm m n
  have h₁ := h false false true
  have h₂ := h false true false
  have h₃ := h false true true
  change (t i a a b = b ↔ t j c c d = d) at h₁
  change (t i a b a = b ↔ t j c d c = d) at h₂
  change (t i a b b = b ↔ t j c d d = d) at h₃
  have p := tc j c c d
  have p' := tc j c d c
  obtain ⟨l,r,s⟩ := ht
  have ne := m.1
  unfold PointEq; grind

/-- The choice of arrows, including the case that the original pair witness uses the opposite order. -/
theorem choose_ternary (pairs : PairCondition B) {q : Bin B} (qc : BC q) (qp : BP q)
    (mov : Moves q) (qm : Minimal q) :
    ∃ t : Tri B, TP t ∧ TC t ∧ ∀ i a b, Arrow q i a b → PointEq t i a b := by
  obtain ⟨i,a,b,m⟩ := mov
  obtain ⟨g,gp,gc,h⟩ := pairs i a b m.1
  suffices loc : ∃ t : Tri B, TP t ∧ TC t ∧ PointEq t i a b by
    obtain ⟨t,tp,tc,ht⟩ := loc
    exact ⟨t,tp,tc,fun _ _ _ n => synchronize qc qp qm tc tp m n ht⟩
  rcases h with h | h | h
  · exact ⟨g,gp,gc,h false false true,h false true false,h false true true⟩
  · exact ⟨g,gp,gc,h false false true,h false true false,h false true true⟩
  · have ab : g i a b b = a := h false true true
    have ba : g i b a a = a := h true false false
    have bb : g i b b b = b := h true true true
    let t : Tri B := fun j x y z => q j x (g j y z z)
    refine ⟨t,fun r x y z hx hy hz => qp r x _ hx (gp r y z z hy hz hz),?_,?_⟩
    · intro j x y z; rcases qc j x (g j y z z) with p | p
      · exact .inl p
      · have u := gc j y z z; dsimp [t]; grind
    · dsimp [t,PointEq]; rw [ab,ba,bb,diag qc,m.2]; simp

/-- The row of a near-unanimity minor at its distinguished point, and the other rows. -/
theorem shrink_rows {h : Bin B} (hc : BC h) {i} (c : B.D i)
    (nu : ∀ d, h i c d = c ∧ h i d c = d) :
    (∀ d, Row h i c d ↔ d = c) ∧ (∀ d, d ≠ c → ¬ Row h i d c) := by
  constructor
  · intro d; constructor
    · rintro ⟨a,ha⟩; exact ha.symm.trans (nu a).1
    · intro e; exact ⟨c,((nu c).1).trans e.symm⟩
  · rintro d ne ⟨a,ha⟩
    rcases hc i d a with e | e
    · exact ne (e.symm.trans ha)
    · have h' := e.symm.trans ha; subst a
      exact ne ((nu d).2.symm.trans ha)

end ConservativeCSP
