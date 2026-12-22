module
public import Std
/-!
# Kearnes–Kiss chains, pathwidth and finite CSPs

This challenge imports only Std. The statements at the end are the
comparison targets. The finite enumerations in the interface are needed to
specify the actual children allowed in a selection plan.
-/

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

end KK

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

namespace KK
namespace Ordinary
structure Lang where
  R : Type
  ar : R → Nat
structure Structure (L : Lang) where
  D : Type
  rel : (r : L.R) → (Fin (L.ar r) → D) → Prop
def Lang.typed (L : Lang) : Sig := ⟨Unit,L.R,L.ar,fun _ _ => ()⟩
def Structure.model {L} (B : Structure L) : Model L.typed := ⟨fun _ => B.D,B.rel⟩
def Finite {L} (B : Structure L) := Enumerated B.D ∧ Enumerated L.R

def Structure.template {L} (B : Structure L) (finite : Finite B) (live : Nonempty B.D) : Template :=
  ⟨L.typed,B.model,[()],by intro u; cases u; simp,finite.2,fun _ => finite.1,fun _ => live⟩

inductive Atom (L : Lang) (X : Type)
  | rel (r : L.R) (args : Fin (L.ar r) → X)
  | eq (a b : X)
def Atom.holds {L} (B : Structure L) (v : X → B.D) : Atom L X → Prop
  | .rel r a => B.rel r (v ∘ a)
  | .eq x y => v x = v y

def PPDef {L} (B : Structure L) {X : Type} (R : (X → B.D) → Prop) := ∃ (m : Nat) (atoms : List (Atom L (X ⊕ Fin m))),
  ∀ a, R a ↔ ∃ z : Fin m → B.D, ∀ b∈atoms, b.holds B (Sum.elim a z)

def Constructs {L G} (B : Structure L) (C : Structure G) := ∃ (n : Nat), n>0 ∧
  ∃ S : ∀ r, (Fin (G.ar r) → (Fin n → B.D)) → Prop,
  (∀ r, PPDef B (fun v : (Fin (G.ar r) × Fin n → B.D) => S r (fun j k => v (j,k)))) ∧
  let power : Structure G := ⟨Fin n → B.D,S⟩
  Nonempty (Hom power.model C.model) ∧ Nonempty (Hom C.model power.model)

inductive HornSym | singleton (b : Bool) | clause
def hornLang : Lang := ⟨HornSym,fun | .singleton _ => 1 | .clause => 3⟩
def horn : Structure hornLang where
  D := Bool
  rel | .singleton b, v => v (0:Fin 1)=b
      | .clause, v => v (0:Fin 3)=true → v (1:Fin 3)=true → v (2:Fin 3)=true


inductive LinSym (p : Nat) | pin (b : Fin p) | zeroSum
def linLang (p : Nat) : Lang := ⟨LinSym p,fun | .pin _ => 1 | .zeroSum => 3⟩
def lin (p : Nat) : Structure (linLang p) where
  D := Fin p
  rel | .pin b, v => v (0:Fin 1) = b
      | .zeroSum, v => ((v (0:Fin 3)).val + (v (1:Fin 3)).val + (v (2:Fin 3)).val) % p = 0

def Prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def Excludes {L} (B : Structure L) :=
  ¬ Constructs B horn ∧ ∀ p : Nat, Prime p → ¬ Constructs B (lin p)

/-- Height-one version. The common unary map need not be invertible. -/
structure WeakChain {σ} (B : Model σ) where
  n : Nat
  len : 2 ≤ n
  d : Nat → Tri B
  poly : ∀ j, TP (d j)
  e : ∀ i, B.D i → B.D i
  first : ∀ i x y z, d 0 i x y z = e i x
  last : ∀ i x y z, d n i x y z = e i z
  even : ∀ j, j < n → j % 2 = 0 → EvenLink (d j) (d (j+1))
  odd : ∀ j, j < n → j % 2 = 1 → OddLink (d j) (d (j+1))
  pad : ∀ j, n < j → d j = d n

/-- The direction of the finite algebraic obstruction theorem used here. -/
def ObstructionInput := ∀ {L} (B : Structure L), Finite B → Nonempty B.D → Excludes B →
  Nonempty (WeakChain B.model)

structure IDB (a : Fin n → Nat) (X : Type) where
  pred : Fin n
  args : Fin (a pred) → X
def IDB.map {a : Fin n → Nat} (f : X → Y) (u : IDB a X) : IDB a Y := ⟨u.pred,f ∘ u.args⟩
def Atom.uses {L} (x : X) : Atom L X → Prop
  | .rel _ a => ∃ j, a j=x
  | .eq a b => a=x ∨ b=x
structure Rule (L : Lang) (a : Fin n → Nat) where
  vars : Nat
  head : IDB a (Fin vars)
  body : List (Atom L (Fin vars))
  previous : Option (IDB a (Fin vars))
  safe : ∀ j, (∃ atom∈body, atom.uses (head.args j)) ∨
    ∃ prior, previous=some prior ∧ ∃ k, prior.args k=head.args j

structure Program (L : Lang) where
  n : Nat
  ar : Fin n → Nat
  goal : Fin n
  nullary : ar goal=0
  rules : List (Rule L ar)

inductive Derives {L} (P : Program L) (I : Structure L) : IDB P.ar I.D → Prop
  | rule (r : Rule L P.ar) (mem : r∈P.rules) (v : Fin r.vars → I.D)
    (facts : ∀ b∈r.body, b.holds I v)
    (premise : ∀ prior, r.previous=some prior → Derives P I (prior.map v)) : Derives P I (r.head.map v)

def LinearDatalog {L} (B : Structure L) := ∃ P : Program L, ∀ I : Structure L, Enumerated I.D →
  (Derives P I ⟨P.goal,fun j => Fin.elim0 (Fin.cast P.nullary j)⟩ ↔ ¬ Nonempty (Hom I.model B.model))


def DalmauInput := ∀ {L} (B : Structure L), Finite B → Nonempty B.D →
  PathwidthDuality B.model → LinearDatalog B
end Ordinary
end KK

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

namespace KK.Search
variable {σ : Sig} {I B : Model σ} {k : Nat}

def pairs (xs : List X) (ys : List Y) (f : X → Y → Z) : List Z :=
  xs.flatMap (fun x => ys.map (f x))

def words (vs : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => [] :: pairs vs (words vs k) List.cons

abbrev Word (X : Type) (k : Nat) := {l : List X // l.length ≤ k}

def rowCode {l : List (Var I)} (small : l.length ≤ k) (b : RowOf B l) : Word (Var B) k :=
  ⟨l.attach.map (fun v => ⟨v.val.1,b v.val v.property⟩),by simpa using small⟩

def decode (l : List (Var I)) (p : Word (Var B) k → Prop) : State I B k :=
  if h : l.length ≤ k then ⟨l,h,fun a => p (rowCode h a)⟩ else start I B k

def configs (vs : List (Var I)) (control : List (Word (Var B) k → Prop)) :=
  pairs (words vs k) control decode

/-- Nondeterministically scan a list. Each occurrence either contributes 1
with evidence yes, or contributes 0 with evidence no. -/
inductive Tally (yes no : X → Prop) : List X → Nat → Prop
  | nil : Tally yes no [] 0
  | take {x xs n} (check : yes x) (rest : Tally yes no xs n) : Tally yes no (x::xs) (n+1)
  | skip {x xs n} (check : no x) (rest : Tally yes no xs n) : Tally yes no (x::xs) n

def Within (i : Nat) (s : State I B k) := ∃ m, m ≤ i ∧ AtStep I B k m s
def Edge (s t : State I B k) := advance s t.bag t.small = t

/-- To certify nonreachability in i+1 steps, account for the full previous
count, exhibiting a path to each counted state and checking its next move. -/
def Gap (L : List (State I B k)) (i n : Nat) (t : State I B k) :=
  t ≠ start I B k ∧ Tally (fun s => Within i s ∧ ¬ Edge s t) (fun _ => True) L n

inductive Counts (L : List (State I B k)) : Nat → Nat → Prop
  | zero {n} (base : Tally (fun s => s = start I B k) (fun s => s ≠ start I B k) L n) :
      Counts L 0 n
  | succ {i n m} (prev : Counts L i n)
      (scan : Tally (Within (i+1)) (Gap L i n) L m) : Counts L (i+1) m

def Accept (L : List (State I B k)) := ∃ n, Counts L L.length n ∧
  Tally (fun s => Within L.length s ∧ ∃ a, s.table a) (fun _ => True) L n

/-- The state enumeration is given by the list of input elements and a
fixed finite list of controls. It can be scanned repeatedly. -/
def Positive (B : Model σ) := ∃ (k : Nat) (control : List (Word (Var B) k → Prop)),
  ∀ (I : Model σ) (vs : List (Var I)), Covers vs →
    let L := configs vs control
    Covers L ∧ L.length ≤ control.length * (vs.length+1)^k ∧
    (Accept L ↔ Nonempty (Hom I B))
end KK.Search

namespace KK.Ordinary
variable {L : Lang}

/-- Every endomorphism is an automorphism. -/
def IsCore (C : Structure L) := ∀ f : Hom C.model C.model,
  ∃ g : Hom C.model C.model, (∀ x, g.map () (f.map () x) = x) ∧
    ∀ x, f.map () (g.map () x) = x

def CoreOf (C B : Structure L) := Finite C ∧ IsCore C ∧
  Nonempty (Hom C.model B.model) ∧ Nonempty (Hom B.model C.model)

def CoreChain (B : Structure L) := ∃ C, CoreOf C B ∧ Nonempty (Chain C.model)

def NecessityInput := ∀ {G} (C : Structure G), Finite C → Nonempty C.D →
  IsCore C → PathwidthDuality C.model → Nonempty (Chain C.model)

def DalmauEquivalence := ∀ {G} (B : Structure G), Finite B → Nonempty B.D →
  (PathwidthDuality B.model ↔ LinearDatalog B)

/-- Four conditions in the order of the manuscript. -/
structure Classification (B : Structure L) : Prop where
  core_path : CoreChain B ↔ PathwidthDuality B.model
  path_linear : PathwidthDuality B.model ↔ LinearDatalog B
  linear_exclusions : LinearDatalog B ↔ Excludes B
end KK.Ordinary

namespace KK.Ordinary
variable {L : Lang}

def Symmetric (P : Program L) := ∀ r ∈ P.rules, ∀ prev, r.previous = some prev →
  ∃ safe, (⟨r.vars,prev,r.body,some r.head,safe⟩ : Rule L P.ar) ∈ P.rules
def SymDatalog (B : Structure L) := ∃ P : Program L, Symmetric P ∧ ∀ I : Structure L, Enumerated I.D →
  (Derives P I ⟨P.goal,fun j => Fin.elim0 (Fin.cast P.nullary j)⟩ ↔ ¬ Nonempty (Hom I.model B.model))

/-- Unrestricted positive Datalog allows several intensional premises. -/
structure FullRule (L : Lang) (a : Fin n → Nat) where
  vars : Nat
  head : IDB a (Fin vars)
  body : List (Atom L (Fin vars))
  previous : List (IDB a (Fin vars))
  safe : ∀ j, (∃ atom∈body, atom.uses (head.args j)) ∨
    ∃ prior ∈ previous, ∃ k, prior.args k=head.args j

structure FullProgram (L : Lang) where
  n : Nat
  ar : Fin n → Nat
  goal : Fin n
  nullary : ar goal=0
  rules : List (FullRule L ar)

inductive FullDerives (P : FullProgram L) (I : Structure L) : IDB P.ar I.D → Prop
  | rule (r : FullRule L P.ar) (mem : r∈P.rules) (v : Fin r.vars → I.D)
    (facts : ∀ b∈r.body, b.holds I v)
    (premise : ∀ prior ∈ r.previous, FullDerives P I (prior.map v)) : FullDerives P I (r.head.map v)

def Datalog (B : Structure L) := ∃ P : FullProgram L, ∀ I : Structure L, Enumerated I.D →
  (FullDerives P I ⟨P.goal,fun j => Fin.elim0 (Fin.cast P.nullary j)⟩ ↔ ¬ Nonempty (Hom I.model B.model))

def HM (B : Structure L) := ∃ (m : Nat) (h : Nat → Tri B.model), 1 ≤ m ∧
  (∀ j, 1 ≤ j → j ≤ m → TP (h j)) ∧ (∀ x y, h 1 () x y y=x) ∧
  (∀ j, 1 ≤ j → j < m → ∀ x y, h j () x x y = h (j+1) () x y y) ∧
  ∀ x y, h m () x x y=y

def CoreHM (B : Structure L) := ∃ C, CoreOf C B ∧ HM C
def BothChains (B : Structure L) := ∃ C, CoreOf C B ∧ Nonempty (Chain C.model) ∧ HM C

inductive OrderSym | pin (b : Bool) | le
def orderLang : Lang := ⟨OrderSym,fun | .pin _ => 1 | .le => 2⟩
def stCon : Structure orderLang where
  D := Bool
  rel | .pin b, v => v (0:Fin 1)=b
      | .le, v => v (0:Fin 2)=true → v (1:Fin 2)=true

def NoLin (B : Structure L) := ∀ p, Prime p → ¬ Constructs B (lin p)
def SymExcludes (B : Structure L) := ¬ Constructs B stCon ∧ NoLin B

structure SymInputs : Prop where
  kazda : ∀ {G} (B : Structure G), Finite B → Nonempty B.D →
    (SymDatalog B ↔ LinearDatalog B ∧ CoreHM B)
  starke : ∀ {G} (B : Structure G), Finite B → Nonempty B.D →
    (CoreHM B ↔ ¬ Constructs B stCon)
  width : ∀ {G} (B : Structure G), Finite B → Nonempty B.D → (Datalog B ↔ NoLin B)

structure SymClassification (B : Structure L) : Prop where
  chains : SymDatalog B ↔ BothChains B
  exclusions : BothChains B ↔ SymExcludes B
  width : SymExcludes B ↔ Datalog B ∧ CoreHM B
end KK.Ordinary

namespace KK
variable {σ : Sig} {B I : Model σ}

abbrev Carrier (B : Model σ) := ∀ i, B.D i

structure Replacement (I B : Model σ) where
  map : ∀ i, I.D i → B.D i → B.D i
  pres : ∀ r x b, I.rel r x → B.rel r b → B.rel r (fun j => map _ (x j) (b j))

def Replacement.id : Replacement I B :=
  ⟨fun _ _ b => b, fun _ _ _ _ hb => hb⟩

def Replacement.comp (g f : Replacement I B) : Replacement I B :=
  ⟨fun i x b => g.map i x (f.map i x b), fun r x b hx hb =>
    g.pres r x _ hx (f.pres r x b hx hb)⟩

abbrev Bin (B : Model σ) := ∀ i, B.D i → B.D i → B.D i
def BP (q : Bin B) : Prop := ∀ r a b, B.rel r a → B.rel r b →
  B.rel r (fun j => q _ (a j) (b j))
def Row (q : Bin B) (i) (c d : B.D i) := ∃ a, q i c a = d

/-- All fresh unary symbols are present even when their input tables are empty. -/
inductive LiftSym (B : Model σ) where
  | tag (r : σ.R) (c : Tuple B.D r) (hc : B.rel r c)
  | unary (i : σ.S) (c : B.D i) (L : B.D i)

def liftSig (B : Model σ) : Sig where
  S := Sigma B.D
  R := LiftSym B
  ar | .tag r _ _ => σ.ar r | .unary .. => 1
  ty | .tag r c _, j => ⟨σ.ty r j, c j⟩ | .unary i c _, _ => ⟨i,c⟩

def liftTarget (q : Bin B) : Model (liftSig B) where
  D := fun p => { d : B.D p.1 // Row q p.1 p.2 d }
  rel | .tag r _ _, x => B.rel r (fun j => (x j).val)
      | .unary _ _ L, x => (x (0 : Fin 1)).val = L

def Arrow (q : Bin B) (i) (a b : B.D i) := a ≠ b ∧ q i a b = b
def Contained (f g : Bin B) := ∀ i a b, Arrow f i a b → Arrow g i a b
def Moves (q : Bin B) := ∃ i a b, Arrow q i a b

def Diag (q : Bin B) := ∀ i x, q i x x = x
def Retr (q : Bin B) := ∀ i x y, q i x (q i x y) = q i x y

theorem enum_sigma {S : Type} {D : S → Type} (eS : Enumerated S) (eD : ∀ i, Enumerated (D i)) :
    Enumerated (Sigma D) := by
  classical
  obtain ⟨ss,hs⟩ := eS
  let vals (i : S) := Classical.choose (eD i)
  refine ⟨ss.flatMap (fun i => (vals i).map (Sigma.mk i)),?_⟩
  rintro ⟨i,x⟩
  exact List.mem_flatMap.mpr ⟨i,hs i,List.mem_map.mpr ⟨x,Classical.choose_spec (eD i) x,rfl⟩⟩

theorem minimum {X : Type u} (n : X → Nat) (p : X → Prop) {x : X} (hx : p x) :
    ∃ a, p a ∧ ∀ b, p b → n a ≤ n b := by
  classical
  suffices H : ∀ k a, n a = k → p a → ∃ z, p z ∧ ∀ b, p b → n z ≤ n b from H _ _ rfl hx
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a e h
    by_cases small : ∃ b, p b ∧ n b < n a
    · obtain ⟨b,hb,lt⟩ := small; exact ih _ (by omega) b rfl hb
    · exact ⟨a,h,fun b hb => by
        apply Nat.le_of_not_gt; intro lt; exact small ⟨b,hb,lt⟩⟩

noncomputable def listing {X : Type} (e : Enumerated X) : List X := Classical.choose
  (minimum List.length Covers (Classical.choose_spec e))
theorem covers {X : Type} (e : Enumerated X) : Covers (listing e) :=
  (Classical.choose_spec (minimum List.length Covers (Classical.choose_spec e))).1
theorem shortest {X : Type} (e : Enumerated X) (l : List X) (h : Covers l) :
    (listing e).length ≤ l.length :=
  (Classical.choose_spec (minimum List.length Covers (Classical.choose_spec e))).2 l h

theorem enum_sub {X : Type} (e : Enumerated X) (p : X → Prop) : Enumerated {x // p x} := by
  classical
  let f (x : X) : Option {x // p x} := if h : p x then some ⟨x,h⟩ else none
  refine ⟨(listing e).filterMap f,?_⟩
  rintro ⟨x,h⟩; exact List.mem_filterMap.mpr ⟨x,covers e x,by simp [f,h]⟩

theorem enum_image {X Y : Type} (e : Enumerated X) (f : X → Y) (h : ∀ y, ∃ x, f x = y) :
    Enumerated Y := by
  refine ⟨(listing e).map f,?_⟩
  intro y; obtain ⟨x,hx⟩ := h y; exact List.mem_map.mpr ⟨x,covers e x,hx⟩

def powerLists : List X → List (List X)
  | [] => [[]]
  | x::xs => powerLists xs ++ (powerLists xs).map (x :: ·)
theorem filter_mem_power (l : List X) (p : X → Bool) : l.filter p ∈ powerLists l := by
  induction l with
  | nil => simp [powerLists]
  | cons x l ih => cases h : p x <;> simp [h,powerLists,ih]

theorem enum_preds {X : Type} (e : Enumerated X) : Enumerated (X → Prop) := by
  classical
  refine ⟨(powerLists (listing e)).map (fun xs a => a ∈ xs),?_⟩
  intro p
  refine List.mem_map.mpr ⟨_,filter_mem_power (listing e) (fun x => decide (p x)),?_⟩
  funext x; apply propext; simp [covers e x]

theorem enum_prod {K L : Type} (e : Enumerated K) (d : Enumerated L) : Enumerated (K × L) := by
  refine ⟨(listing e).flatMap (fun x => (listing d).map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩; exact List.mem_flatMap.mpr ⟨x,covers e _,List.mem_map.mpr ⟨y,covers d _,rfl⟩⟩

theorem enum_pi (n) (D : Fin n → Type) (e : ∀ i, Enumerated (D i)) : Enumerated (∀ i, D i) := by
  induction n with
  | zero => exact ⟨[fun i => Fin.elim0 i],fun f => by simp; funext i; exact Fin.elim0 i⟩
  | succ n ih =>
    let F (p : D 0 × (∀ i : Fin n, D i.succ)) : (∀ i, D i) := Fin.cases p.1 p.2
    apply enum_image (enum_prod (e 0) (ih (fun i => D i.succ) (fun i => e i.succ))) F
    intro f; exact ⟨(f 0,fun j => f j.succ),by funext j; exact Fin.cases rfl (fun _ => rfl) j⟩

namespace Template
abbrev ss (T : Template) : Enumerated T.σ.S := ⟨T.sorts,T.cover⟩
noncomputable def size (T : Template) (i) := (listing (T.ds i)).length
end Template

theorem enum_inj {X Y : Type} (e : Enumerated Y) (f : X → Y)
    (inj : ∀ a b, f a = f b → a = b) : Enumerated X := by
  let P (y : Y) := ∃ x, f x = y
  apply enum_image (enum_sub e P) (fun y => Classical.choose y.property)
  intro x
  exact ⟨⟨f x,x,rfl⟩,inj _ _ (Classical.choose_spec (show P (f x) from ⟨x,rfl⟩))⟩

theorem enum_dep {S : Type} {D : S → Type} (es : Enumerated S) (e : ∀ i, Enumerated (D i)) :
    Enumerated (∀ i, D i) := by
  apply enum_inj (enum_preds (enum_sigma es e)) (fun f v => f v.1 = v.2)
  intro a b h; funext i
  exact Eq.mpr (congrFun h ⟨i,b i⟩) rfl

theorem enum_fn {X Y : Type} (ex : Enumerated X) (ey : Enumerated Y) : Enumerated (X → Y) :=
  enum_dep ex (fun _ => ey)

def listSig (σ : Sig) (K : σ.S → Type) : Sig where
  S := Sigma K
  R := (r : σ.R) × ((j : Fin (σ.ar r)) → K (σ.ty r j))
  ar := fun p => σ.ar p.1
  ty := fun p j => ⟨σ.ty p.1 j,p.2 j⟩

abbrev Lists (B : Model σ) (K : σ.S → Type) := ∀ i, K i → B.D i → Prop
def listTarget {K} (L : Lists B K) (ok : (listSig σ K).R → Prop) : Model (listSig σ K) where
  D := fun p => { d : B.D p.1 // L p.1 p.2 d }
  rel := fun p a => ok p ∧ B.rel p.1 (fun j => (a j).val)

def ClosedAt (B : Model σ) (i) (A : B.D i → Prop) :=
  ∀ {K : Type} (f : Op B K), Pres f → ∀ xs : K → B.D i, (∀ k, A (xs k)) → A (f i xs)
def whole {X : Type} : (X → Prop) × (X → X) := (fun _ => True,id)

namespace Template
def Valid (T : Template) (s i) (a : (T.B.D i → Prop) × (T.B.D i → T.B.D i)) :=
  ClosedAt T.B i a.1 ∧ (∃ x, a.1 x) ∧ (∀ x, a.1 x → a.1 (a.2 x)) ∧
  (∀ x, a.2 (a.2 x) = a.2 x) ∧
  (i = s → ∃ x, ¬ (a.1 x ∧ a.2 x = x)) ∧
  (i ≠ s → ∀ x, a.1 x) ∧ (T.size s < T.size i → a = whole)
abbrev Idx (T : Template) (s i) := {a // T.Valid s i a}
def domainAt (T : Template) (s) : Lists T.B (T.Idx s) :=
  fun _ a x => a.val.1 x ∧ a.val.2 x = x

def compatible (T : Template) (s) (p : (listSig T.σ (T.Idx s)).R) :=
  ∀ a, T.B.rel p.1 a → T.B.rel p.1 (fun j => (p.2 j).val.2 (a j))
abbrev reduced (T : Template) (s) := listTarget (T.domainAt s) (T.compatible s)
theorem enum_idx (T : Template) (s i) : Enumerated (T.Idx s i) :=
  enum_sub (enum_prod (enum_preds (T.ds i)) (enum_fn (T.ds i) (T.ds i))) _
theorem live_idx (T : Template) (s i) (p : T.Idx s i) : ∃ x, T.domainAt s i p x := by
  obtain ⟨_,⟨x,hx⟩,stable,r,_⟩ := p.property
  exact ⟨_,stable x hx,r x⟩

noncomputable def children (T : Template) (s i) := listing (T.enum_idx s i)
noncomputable def subtemplate (T : Template) (s : T.σ.S) : Template where
  σ := listSig T.σ (T.Idx s)
  B := T.reduced s
  sorts := T.sorts.flatMap (fun i => (T.children s i).map (Sigma.mk i))
  cover := by rintro ⟨i,p⟩; exact List.mem_flatMap.mpr ⟨i,T.cover _,List.mem_map.mpr ⟨p,covers _ p,rfl⟩⟩
  rels := enum_sigma T.rels (fun r => enum_pi _ _ (fun j => T.enum_idx s (T.σ.ty r j)))
  ds := fun p => enum_sub (T.ds p.1) (T.domainAt s p.1 p.2)
  live := by
    rintro ⟨i,p⟩; obtain ⟨x,h⟩ := T.live_idx s i p; exact ⟨x,h⟩

end Template

def Immobile (q : Bin B) (i) := ∀ a b, q i a b = a
def Active (q : Bin B) (i) := ¬ Immobile q i

def Repeated (G : Replacement I B) : Nat → Replacement I B
  | 0 => .id
  | n+1 => G.comp (Repeated G n)

namespace Template
def TopActive (T : Template) (q : Bin T.B) (s : T.σ.S) :=
  ∀ i, T.size s < T.size i → Immobile q i

end Template
variable {q : Bin B}
def tagVal (d : Diag q) : Carrier (liftTarget q) :=
  fun p => ⟨p.2,p.2,d _ _⟩

namespace Template
theorem lift_symbols (T : Template) : Enumerated (LiftSym T.B) := by
  let tags := enum_sigma T.rels (fun r => enum_sub (enum_pi _ _ (fun j => T.ds (T.σ.ty r j))) (T.B.rel r))
  let units := enum_sigma T.ss (fun i => enum_prod (T.ds i) (T.ds i))
  refine ⟨(listing tags).map (fun p => LiftSym.tag p.1 p.2.val p.2.property) ++
    (listing units).map (fun p => LiftSym.unary p.1 p.2.1 p.2.2),?_⟩
  intro r; cases r with
  | tag r c h => exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r,c,h⟩,covers tags _,rfl⟩)
  | unary i c L => exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,c,L⟩,covers units _,rfl⟩)

noncomputable def lift (T : Template) (q : Bin T.B) (d : Diag q) : Template where
  σ := liftSig T.B
  B := liftTarget q
  sorts := listing (enum_sigma T.ss T.ds)
  cover := covers _
  rels := T.lift_symbols
  ds := fun p => enum_sub (T.ds p.1) (Row q p.1 p.2)
  live := fun p => ⟨tagVal d p⟩

end Template
def Absorbs (B : Model σ) (z : Carrier B) := ∃ s : Bin B, BP s ∧ Diag s ∧
  (∀ i x, s i (z i) x = z i) ∧ ∀ i x, s i x (z i) = z i

namespace Select
def Stable (B : Model σ) (i) (A : B.D i → Prop) :=
  ∀ {K : Type} (f : Op B K), Pres f → (∀ j a, f j (fun _ => a) = a) →
    ∀ v, (∀ k, A (v k)) → A (f i v)

/-- At maximum size a list is proper. At smaller sizes it can be full. -/
def Valid (T : Template) (k : Nat) (i) (A : T.B.D i → Prop) :=
  (∃ x, A x) ∧ Stable T.B i A ∧ (T.size i = k → ∃ x, ¬ A x)
abbrev Index (T : Template) (k : Nat) (i) := {A // Valid T k i A}
def domains (T : Template) (k : Nat) : Lists T.B (Index T k) := fun _ p => p.val
abbrev target (T : Template) (k : Nat) := listTarget (domains T k) (fun _ => True)

noncomputable def child (T : Template) (k : Nat) : Template where
  σ := listSig T.σ (Index T k)
  B := target T k
  sorts := listing (enum_sigma T.ss (fun i => enum_sub (enum_preds (T.ds i)) (Valid T k i)))
  cover := covers _
  rels := enum_sigma T.rels (fun r => enum_pi _ _ (fun j =>
    enum_sub (enum_preds (T.ds (T.σ.ty r j))) (Valid T k _)))
  ds := fun p => enum_sub (T.ds p.1) p.2.val
  live := by
    intro p; obtain ⟨x,hx⟩ := p.2.property.1; exact ⟨x,hx⟩

/-- A single exponent works for every endomap in every sort, hence for
every component of every replacement, independently of the input. -/
def Uniform (T : Template) (n : Nat) := 0 < n ∧
  ∀ (I : Model T.σ) (g : Replacement I T.B) i x y,
    (Repeated g n).map i x ((Repeated g n).map i x y) = (Repeated g n).map i x y

def pinSig (B : Model σ) : Sig where
  S := σ.S
  R := σ.R ⊕ Var B
  ar | .inl r => σ.ar r | .inr _ => 1
  ty | .inl r => σ.ty r | .inr a => fun _ => a.1

def named (B : Model σ) : Model (pinSig B) where
  D := B.D
  rel | .inl r, x => B.rel r x
      | .inr a, x => x (0 : Fin 1) = a.2

def Decisions (B : Model σ) := Search.Clocked (named B) ∧ Search.Positive (named B)

/-- At each internal node the first subtree selects solutions on the
strictly smaller tag lists, and the second on the restricted template.
The decision bounds and the exponent are independent of the instance. -/
inductive Plan : Template → Type 1 where
  | leaf {T : Template} (decisions : Decisions T.B) (small : ∀ i, T.size i < 2) : Plan T
  | step {T : Template} (decisions : Decisions T.B)
      (k : Nat) (big : 2 ≤ k) (ub : ∀ i, T.size i ≤ k)
      (q : Bin T.B) (hp : BP q) (hd : Diag q) (hr : Retr q)
      (s : T.σ.S) (c d : T.B.D s) (ar : Arrow q s c d) (top : T.TopActive q s)
      (n : Nat) (unif : Uniform T n) (liftDecisions : Decisions (liftTarget q))
      (meet : Absorbs (liftTarget q) (tagVal hd))
      (tags : Plan (child (T.lift q hd) k)) (rest : Plan (T.subtemplate s)) : Plan T

end Select
end KK

namespace KK
namespace Encoding
variable {σ : Sig}
def sig (σ : Sig) : Sig where
  S := Unit
  R := Sum σ.R σ.S
  ar | .inl r => σ.ar r | .inr _ => 1
  ty := fun _ _ => ()

def code (B : Model σ) : Model (sig σ) where
  D := fun _ => Var B
  rel | .inl r, xs => ∃ a : Tuple B.D r, B.rel r a ∧ ∀ j, xs j = ⟨_,a j⟩
      | .inr i, xs => (xs (0 : Fin 1)).1 = i

end Encoding
/-- Indices run from 1 to m. Padding away from this interval simplifies
composition. -/
structure HMChain (B : Model σ) where
  m : Nat
  pos : 1 ≤ m
  h : Nat → Tri B
  poly : ∀ j, TP (h j)
  idem : ∀ j, TriId (h j)
  first : ∀ i x y, h 1 i x y y = x
  link : ∀ j, 1 ≤ j → j < m → ∀ i x y, h j i x x y = h (j+1) i x y y
  last : ∀ i x y, h m i x x y = y

open Ordinary
namespace Select
def flatLang (σ : Sig) : Lang := ⟨(Encoding.sig σ).R,(Encoding.sig σ).ar⟩

def flat {σ} (B : Model σ) : Structure (flatLang σ) := ⟨Var B,(Encoding.code B).rel⟩

/-- If there are no sorts only the nullary facts need checking. -/
def SymTests (T : Template) := Nonempty T.σ.S → SymDatalog (flat (named T.B))

/-- Inspect every decision site, including the intermediate pinned
replacement instance before the lists are formed. -/
def Plan.allSymmetric {T} (p : Plan T) : Prop := by
  induction p with
  | @leaf U _ _ => exact SymTests U
  | @step U _ _ _ _ q _ hd _ _ _ _ _ _ _ _ _ _ _ _ left right =>
    exact SymTests U ∧ SymTests (U.lift q hd) ∧ left ∧ right

end Select
end KK

namespace KK

/-- The many-sorted result, including arbitrary finite relations. -/
theorem kearnesKiss (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) : PathwidthDuality T.B := by
  sorry

/-- The searches for negative and positive instances, given bounded pathwidth
duality. This implication has no literature hypotheses. -/
theorem pathwidthSearch (T : Template) (pw : PathwidthDuality T.B) :
    Search.Clocked T.B ∧ Search.Positive T.B := by
  sorry

/-- The finite-domain result with the two explicit families of forbidden
pp-constructions. The search for positive instances uses inductive counting. -/
theorem finiteCSP (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) {L : Ordinary.Lang} (B : Ordinary.Structure L)
    (finite : Ordinary.Finite B) (ex : Ordinary.Excludes B) :
    PathwidthDuality B.model ∧ Search.Clocked B.model ∧ Search.Positive B.model := by
  sorry

/-- A linear Datalog program derives its goal exactly on unsatisfiable inputs. -/
theorem linearDatalog (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (dalmau : Ordinary.DalmauInput)
    {L : Ordinary.Lang} (B : Ordinary.Structure L) (finite : Ordinary.Finite B)
    (ex : Ordinary.Excludes B) : Ordinary.LinearDatalog B := by
  sorry

/-- th:typed including mixed empty and nonempty sorts and nullary symbols. -/
theorem typed (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    {σ : Sig} (B : Model σ) (ss : Enumerated σ.S) (rs : Enumerated σ.R)
    (ds : ∀ i, Enumerated (B.D i)) (c : Chain B) : PathwidthDuality B := by
  sorry

/-- lem:kk-boolean. This implication uses no literature assumptions. -/
theorem excludes_of_chain {L} (B : Ordinary.Structure L) (c : Chain B.model) :
    Ordinary.Excludes B := by
  sorry

/-- The new implication (i) to (ii) in th:main, isolated from necessity,
the algebraic obstruction theorem and Dalmau's correspondence. -/
theorem core_pathwidth (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    {L} (B : Ordinary.Structure L) (h : Ordinary.CoreChain B) : PathwidthDuality B.model := by
  sorry

/-- th:main. All earlier results used as inputs are arguments. -/
theorem classification (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (bkl : Ordinary.NecessityInput)
    (dalmau : Ordinary.DalmauEquivalence) {L} (B : Ordinary.Structure L)
    (finite : Ordinary.Finite B) (live : Nonempty B.D) : Ordinary.Classification B := by
  sorry

/-- cor:symmetric with both chains on the same core. -/
theorem symmetric (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (bkl : Ordinary.NecessityInput)
    (dalmau : Ordinary.DalmauEquivalence) (refs : Ordinary.SymInputs)
    {L} (B : Ordinary.Structure L) (finite : Ordinary.Finite B) (live : Nonempty B.D) :
    Ordinary.SymClassification B := by
  sorry

/-- prop:transfer stated with the activity hypothesis and the paper's width convention. -/
theorem width_bound (T : Template) {q : Bin T.B} (hp : BP q) (hd : Diag q) (hr : Retr q)
    {s : T.σ.S} (active : Active q s) (top : T.TopActive q s) {j t}
    (liftDual : ObstructionDual (liftTarget q) (j+1))
    (subDual : ObstructionDual (T.reduced s) (t+1)) :
    ObstructionDual T.B (t+j+1+1) := by
  sorry

/-- lem:nu-search. A move and an absorbing binary polymorphism on the
replacement template exist even in the near-unanimity base case. -/
theorem absorbing_tags (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) (big : ∃ i, 2 ≤ T.size i) :
    ∃ (q : Bin T.B) (d : Diag q), BP q ∧ Retr q ∧ Moves q ∧
      Absorbs (liftTarget q) (tagVal d) := by
  sorry

/-- The finite recursion underlying th:search. Its interpretation and
coordinate readout are in KK.Plan and KK.Readout. -/
theorem selection_plan (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) : Nonempty (Select.Plan T) := by
  sorry

/-- Last paragraph of the search appendix. All singleton decision tests
in the fixed tree have symmetric linear Datalog programs after encoding. -/
theorem symmetric_plan (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (dal : Ordinary.DalmauInput) (refs : Ordinary.SymInputs) (T : Template)
    (c : Chain T.B) (h : HMChain T.B) : ∃ p : Select.Plan T, p.allSymmetric := by
  sorry

end KK
