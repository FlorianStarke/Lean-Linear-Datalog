import Std
/-! Finite checks for the second example in the appendix (sec:phases).
All checks use kernel reduction over the displayed finite domains. -/
namespace ConservativeCSP.Phases
abbrev D := Fin 4
def level (x : D) : Nat := if x=0 then 0 else if x=3 then 2 else 1
def C (x y : D) : Bool := decide (level y = level x + 1)
def E (x y : D) : Bool :=
  [(0,0),(3,3),(1,2),(2,1),(1,3),(2,3)].contains (x,y)

def t (x y z : D) : D := if level x < level y ∧ level x < level z then y else x
def q (x y : D) : D := if level x < level y then y else x
def g (x y z : D) : D := if y=z ∧ level x ≤ level y then y else q (q x y) z
def m (x y z : D) : D :=
  if x=y ∨ x=z then x else if y=z then y else q (q x y) z

theorem conservative : ∀ x y z : D, (t x y z=x ∨ t x y z=y) ∧
    (g x y z=x ∨ g x y z=y ∨ g x y z=z) ∧ (m x y z=x ∨ m x y z=y ∨ m x y z=z) := by
  decide

theorem pair_tables :
    (∀ x y : D, level x < level y →
      t x x y=x ∧ t x y x=x ∧ t x y y=y ∧ t y y x=y ∧ t y x y=y ∧ t y x x=y) ∧
    (∀ x y : D, level x = level y → g x x y=x ∧ g x y x=x ∧ g y x x=x) ∧
    (∀ x y : D, m x x y=x ∧ m x y x=x ∧ m y x x=x) ∧
    (∀ x y : D, t x y y=q x y ∧ q x (q y x)=q x y ∧ q x (q x y)=q x y) := by
  decide

/-- On a restricted C-fact the three second entries cannot contain
all three of 1, 2 and 3 when the target sort misses one of them. -/
theorem preservation : ∀ a b c x y z : D,
    (C a x → C b y → C c z →
      C (t a b c) (t x y z) ∧ C (g a b c) (g x y z) ∧
      (¬ (1 ∈ [x,y,z] ∧ 2 ∈ [x,y,z] ∧ 3 ∈ [x,y,z]) → C (m a b c) (m x y z))) ∧
    (E a x → E b y → E c z →
      E (t a b c) (t x y z) ∧ E (g a b c) (g x y z) ∧ E (m a b c) (m x y z)) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 3000000 in
  set_option synthInstance.maxSize 4096 in
  decide +kernel

def domain : List D := [0,1,2,3]
def minus (l : List D) : List (List D) := l.map (fun x => l.erase x)
def rows (l : List D) : List (List D) := l.map (fun a => l.filter (fun b => decide (q a b = b)))
def profile (ls : List (List D)) : List Nat :=
  [4,3,2,1].map (fun n => (ls.filter (fun l => decide (l.length=n))).length)
def D₁ := minus domain
def D₂ := minus (domain.erase 0) ++ D₁.drop 1

/-- Exact multiplicities, from size four down to singletons. -/
theorem profiles :
    rows domain = [[0,1,2,3],[1,3],[2,3],[3]] ∧
    profile [domain] = [1,0,0,0] ∧ profile (rows domain) = [1,0,2,1] ∧
    profile D₁ = [0,4,0,0] ∧ profile (D₁.flatMap rows) = [0,3,4,5] ∧
    profile D₂ = [0,3,3,0] := by decide

/-- All the codomains of the C-facts in the three leaves miss a value.
The tag of such a codomain is nonzero. -/
theorem leaf_domains :
    (∀ a b : D, C a b → ∀ x y z : D,
      q b x = x → q b y = y → q b z = z →
      ¬ (1 ∈ [x,y,z] ∧ 2 ∈ [x,y,z] ∧ 3 ∈ [x,y,z])) ∧
    (∀ l ∈ D₂, ¬ (1 ∈ l ∧ 2 ∈ l ∧ 3 ∈ l)) := by
  set_option maxRecDepth 10000 in
  decide +kernel
end ConservativeCSP.Phases
