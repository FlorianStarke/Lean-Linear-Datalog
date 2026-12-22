module
public import KK.CoreSpec
@[expose] public section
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
