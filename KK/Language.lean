module
public import KK.Statement

@[expose] public section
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
