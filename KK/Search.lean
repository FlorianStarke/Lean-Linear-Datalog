module
public import KK.Statement
/-! An explicit bounded-register search. Each state stores at most k input
elements and a table on these elements. A move guesses a new bag and computes
its table from the old one and the induced input facts. -/
@[expose] public section
namespace KK
namespace Search
variable {σ : Sig} {I B : Model σ} {k : Nat}
abbrev RowOf (B : Model σ) (l : List (Var I)) := (v : Var I) → v ∈ l → B.D v.1
structure State (I B : Model σ) (k : Nat) where
  bag : List (Var I)
  small : bag.length ≤ k
  table : RowOf B bag → Prop

def start (I B : Model σ) (k : Nat) : State I B k := ⟨[],Nat.zero_le _,fun _ => True⟩

def good {l : List (Var I)} (b : RowOf B l) :=
  ∀ r x, I.rel r x → ∀ h : ∀ j, (⟨σ.ty r j,x j⟩ : Var I) ∈ l,
    B.rel r (fun j => b ⟨_,x j⟩ (h j))

def advance (s : State I B k) (l : List (Var I)) (h : l.length ≤ k) : State I B k :=
  ⟨l,h,fun b => good b ∧ ∃ a, s.table a ∧ ∀ v ha hb, a v ha = b v hb⟩

inductive Reached (I B : Model σ) (k : Nat) : State I B k → Prop
  | startHere : Reached I B k (start I B k)
  | move {s} (prev : Reached I B k s) (l) (h) : Reached I B k (advance s l h)

def refuted (I B : Model σ) (k : Nat) :=
  ∃ s : State I B k, Reached I B k s ∧ ∀ b, ¬s.table b

/-- A concrete coNL upper bound, hence an NL upper bound by complementation.
The bag capacity is a constant depending only on the target. -/
def Decides (B : Model σ) := ∃ k, ∀ I : Model σ, Enumerated (Var I) →
  (refuted I B k ↔ ¬ Nonempty (Hom I B))
/-- Reachability in exactly m bag changes. -/
inductive AtStep (I B : Model σ) (k : Nat) : Nat → State I B k → Prop
  | init : AtStep I B k 0 (start I B k)
  | step {m s} (prev : AtStep I B k m s) (l) (h) :
      AtStep I B k (m+1) (advance s l h)

/-- A polynomial clock, uniform over input structures. The exponent is the
bag capacity, and the factor depends only on the fixed template. -/
def Clocked (B : Model σ) := ∃ k c : Nat, ∀ I : Model σ, ∀ vs : List (Var I), Covers vs →
  ((∃ (m : Nat) (s : State I B k), m ≤ c * (vs.length+1)^k ∧
    AtStep I B k m s ∧ ∀ b, ¬s.table b) ↔ ¬ Nonempty (Hom I B))
end Search
end KK
