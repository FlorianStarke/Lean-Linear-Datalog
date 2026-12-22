module
public import KK.Statement

@[expose] public section
namespace KK
/-- Only the positive finite arities of this family are used. The projection
and composition laws include all reindexings of those arities. -/
structure Clone (A : Type) where
  mem : (K : Type) → ((K → A) → A) → Prop
  proj : ∀ {K : Type}, Enumerated K → ∀ k : K, mem K (fun v => v k)
  comp : ∀ {J K : Type}, Enumerated J → Nonempty J → Enumerated K → Nonempty K →
    ∀ f, mem J f → ∀ g : J → (K → A) → A, (∀ j, mem K (g j)) →
      mem K (fun v => f (fun j => g j v))
  idem : ∀ {K : Type}, Enumerated K → Nonempty K → ∀ f, mem K f → ∀ x, f (fun _ => x) = x

namespace Clone
variable {A : Type}
def HasKK (F : Clone A) := ∃ n : Nat, 2 ≤ n ∧ ∃ d : Nat → A → A → A → A,
  (∀ j, F.mem (Fin 3) (fun v => d j (v 0) (v 1) (v 2))) ∧
  (∀ x y z, d 0 x y z = x) ∧ (∀ x y z, d n x y z = z) ∧
  (∀ j, j < n → j % 2 = 0 → ∀ x y, d j x y y = d (j+1) x y y ∧
    d j x y x = d (j+1) x y x) ∧
  (∀ j, j < n → j % 2 = 1 → ∀ x y, d j x x y = d (j+1) x x y)

def HasNU (F : Clone A) := ∃ K : Type, Enumerated K ∧ (∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  ∃ f, F.mem K f ∧ ∀ (x y : A) (p : K), f (spike p x y) = x

/-- Each column contains y at least once. Applying the operation row by
row yields the missing all-x vertex. Repeated columns are allowed. -/
def HasCube (F : Clone A) := ∃ n : Nat, 2 ≤ n ∧ ∃ K : Type, Enumerated K ∧ Nonempty K ∧
  ∃ f, F.mem K f ∧ ∃ matrix : Fin n → K → Bool,
    (∀ k, ∃ i, matrix i k = true) ∧
    ∀ (x y : A) (i : Fin n), f (fun k => if matrix i k then y else x) = x

def HasBlocker (F : Clone A) := ∃ C D : A → Prop, (∀ x, C x → D x) ∧
  (∃ x, C x) ∧ (∃ x, D x ∧ ¬ C x) ∧
  ∀ {K : Type}, Enumerated K → Nonempty K → ∀ f, F.mem K f →
    ∃ k : K, ∀ xs : K → A, (∀ j, D (xs j)) → C (xs k) → C (f xs)
end Clone

/-- Consequence of Kearnes–Kiss and Berman et al. for a finite carrier. -/
def CubeNUInput := ∀ {A : Type}, Enumerated A → Nonempty A →
  ∀ F : Clone A, F.HasKK → F.HasCube → F.HasNU
/-- The projectivity part of the idempotent cube term blocker theorem. -/
def CubeBlockerInput := ∀ {A : Type}, Enumerated A → Nonempty A →
  ∀ F : Clone A, ¬ F.HasCube → F.HasBlocker
end KK
