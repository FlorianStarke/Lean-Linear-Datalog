module
public import Std

@[expose] public section
namespace KK
structure Sig where
  S : Type
  R : Type
  ar : R → Nat
  ty : (r : R) → Fin (ar r) → S

abbrev Tuple {σ : Sig} (D : σ.S → Type) (r : σ.R) := (j : Fin (σ.ar r)) → D (σ.ty r j)
structure Model (σ : Sig) where
  D : σ.S → Type
  rel : (r : σ.R) → Tuple D r → Prop

structure Hom {σ : Sig} (A B : Model σ) where
  map : ∀ i, A.D i → B.D i
  pres : ∀ r x, A.rel r x → B.rel r (fun j => map _ (x j))

variable {σ : Sig} {A B I P : Model σ}

abbrev Op (B : Model σ) (K : Type) := ∀ i, (K → B.D i) → B.D i
def Pres {K : Type} (f : Op B K) : Prop :=
  ∀ r (a : K → Tuple B.D r), (∀ k, B.rel r (a k)) →
    B.rel r (fun j => f _ (fun k => a k j))
abbrev Tri (B : Model σ) := ∀ i, B.D i → B.D i → B.D i → B.D i
def TP (t : Tri B) : Prop := ∀ r x y z, B.rel r x → B.rel r y → B.rel r z →
  B.rel r (fun j => t _ (x j) (y j) (z j))
abbrev Var (I : Model σ) := Sigma I.D
def Enumerated (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs
/-- A path decomposition in the usual running-intersection formulation.
Only indices strictly below the number of bags are used. -/
structure PathDecomp (P : Model σ) (k : Nat) where
  n : Nat
  positive : 0 < n
  bag : Nat → List (Var P)
  small : ∀ t, t<n → (bag t).length ≤ k
  cover : ∀ v, ∃ t, t<n ∧ v ∈ bag t
  convex : ∀ v a b c, a≤b → b≤c → c<n → v∈bag a → v∈bag c → v∈bag b
  facts : ∀ r x, P.rel r x → ∃ t, t<n ∧ ∀ j, (⟨σ.ty r j,x j⟩ : Var P) ∈ bag t

def ObstructionDual (B : Model σ) (k : Nat) := ∀ I : Model σ, Enumerated (Var I) →
  ¬ Nonempty (Hom I B) → ∃ P : Model σ, Enumerated (Var P) ∧ Nonempty (PathDecomp P k) ∧
    Nonempty (Hom P I) ∧ ¬ Nonempty (Hom P B)
def PathwidthDuality (B : Model σ) := ∃ k, ObstructionDual B k

noncomputable def spike {K : Type} (p : K) (a b : X) (k : K) : X := by
  classical exact if k = p then b else a
def NU {K} (f : Op B K) (i) (a b : B.D i) :=
  ∀ p : K, f i (spike p a b) = a ∧ f i (spike p b a) = b
structure Operation (B : Model σ) where
  K : Type
  finite : Enumerated K
  three : ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c
  op : Op B K
  poly : Pres op
  idem : ∀ i x, op i (fun _ => x) = x

def allNU (B : Model σ) := ∃ f : Operation B, ∀ i (a b : B.D i), NU f.op i a b
def Covers (l : List X) := ∀ x, x ∈ l
structure Template where
  σ : Sig
  B : Model σ
  sorts : List σ.S
  cover : Covers sorts
  rels : Enumerated σ.R
  ds : ∀ i, Enumerated (B.D i)
  live : ∀ i, Nonempty (B.D i)


def OneSortedNU := ∀ T : Template, (∃ i, ∀ j : T.σ.S, j=i) → allNU T.B → PathwidthDuality T.B

def TriId (t : Tri B) := ∀ i x, t i x x x = x
def EvenLink (t u : Tri B) := ∀ i x y, t i x y y = u i x y y ∧ t i x y x = u i x y x
def OddLink (t u : Tri B) := ∀ i x y, t i x x y = u i x x y

/-- An alternating Kearnes–Kiss chain. Index 0 is an even link. -/
structure Chain (B : Model σ) where
  n : Nat
  len : 2 ≤ n
  d : Nat → Tri B
  poly : ∀ j, TP (d j)
  idem : ∀ j, TriId (d j)
  first : ∀ i x y z, d 0 i x y z = x
  last : ∀ i x y z, d n i x y z = z
  even : ∀ j, j < n → j % 2 = 0 → EvenLink (d j) (d (j+1))
  odd : ∀ j, j < n → j % 2 = 1 → OddLink (d j) (d (j+1))

abbrev Carrier (B : Model σ) := ∀ i, B.D i
def productOp {K : Type} (f : Op B K) (xs : K → Carrier B) : Carrier B :=
  fun i => f i (fun j => xs j i)

/-- Projectivity on the product of the domains, for all finite-arity
idempotent polymorphisms. -/
structure Blocker (B : Model σ) where
  C : Carrier B → Prop
  D : Carrier B → Prop
  sub : ∀ x, C x → D x
  inside : ∃ x, C x
  outside : ∃ x, D x ∧ ¬ C x
  absorb : ∀ {K : Type}, Enumerated K → Nonempty K → ∀ f : Op B K, Pres f →
    (∀ i x, f i (fun _ => x) = x) → ∃ k : K, ∀ xs : K → Carrier B,
      (∀ j, D (xs j)) → C (xs k) → C (productOp f xs)

/-- Literature input: combined cube term and blocker theorems in the
join-semidistributive case. It does not assert any pathwidth conclusion. -/
def BlockerInput := ∀ T : Template, Nonempty (Chain T.B) → ¬ allNU T.B → Nonempty (Blocker T.B)
end KK
