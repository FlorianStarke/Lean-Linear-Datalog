import ConservativeCSP.Encoding
/-! Ordinary relational vocabularies, primitive positive formulas and powers,
linear Datalog with least-derivation semantics, and Kearnes--Kiss identities. -/
namespace ConservativeCSP
namespace Ordinary
structure Lang where
  R : Type
  ar : R → Nat
structure Structure (L : Lang) where
  D : Type
  rel : (r : L.R) → (Fin (L.ar r) → D) → Prop
def Lang.typed (L : Lang) : Sig := ⟨Unit,L.R,L.ar,fun _ _ => ()⟩
def Structure.model {L} (B : Structure L) : Model L.typed := ⟨fun _ => B.D,B.rel⟩
def Structure.pol {L} (B : Structure L) {n : Nat} (f : (Fin n → B.D) → B.D) :=
  ∀ r (a : Fin n → (Fin (L.ar r) → B.D)), (∀ k, B.rel r (a k)) → B.rel r (fun j => f (fun k => a k j))
def Finite {L} (B : Structure L) := Enumerated B.D ∧ Enumerated L.R ∧ Nonempty B.D

def Structure.template {L} (B : Structure L) (finite : Finite B) : Template :=
  ⟨L.typed,B.model,[()],by intro u; cases u; simp,finite.2.1,fun _ => finite.1,fun _ => finite.2.2⟩

def Named {L} (B : Structure L) (U : B.D → Prop) := ∃ r, L.ar r = 1 ∧
  ∀ t, B.rel r t ↔ ∀ j, U (t j)
def Conservative {L} (B : Structure L) := ∀ U, Named B U

theorem poly_cons {L} {B : Structure L} (c : Conservative B) {n}
    {f : (Fin n → B.D) → B.D} (poly : B.pol f) (xs : Fin n → B.D) : ∃ k, f xs = xs k := by
  obtain ⟨r,ar,h⟩ := c (fun x => ∃ k, x=xs k)
  have pres := poly r (fun k _ => xs k) (fun k => (h _).2 (fun _ => ⟨k,rfl⟩))
  exact (h _).1 pres ⟨0,by omega⟩

def IsCore {L} (B : Structure L) := ∀ h : Hom B.model B.model,
  ∃ g : Hom B.model B.model, (∀ x, g.map () (h.map () x)=x) ∧ (∀ x, h.map () (g.map () x)=x)

theorem conservative_core {L} {B : Structure L} (c : Conservative B) : IsCore B := by
  intro h; have fix (x : B.D) : h.map () x = x := by
    obtain ⟨r,ar,hx⟩ := c (fun y => y=x)
    have pr := h.pres r (fun _ => x) ((hx _).2 (fun _ => rfl))
    exact (hx _).1 pr ⟨0,by omega⟩
  exact ⟨h,fun x => (fix _).trans (fix x),fun x => (fix _).trans (fix x)⟩

inductive Atom (L : Lang) (X : Type)
  | rel (r : L.R) (args : Fin (L.ar r) → X)
  | eq (a b : X)
def Atom.map {L} (f : X → Y) : Atom L X → Atom L Y
  | .rel r a => .rel r (f ∘ a)
  | .eq x y => .eq (f x) (f y)
def Atom.holds {L} (B : Structure L) (v : X → B.D) : Atom L X → Prop
  | .rel r a => B.rel r (v ∘ a)
  | .eq x y => v x = v y

def PPDef {L} (B : Structure L) {X : Type} (R : (X → B.D) → Prop) := ∃ (m : Nat) (atoms : List (Atom L (X ⊕ Fin m))),
  ∀ a, R a ↔ ∃ z : Fin m → B.D, ∀ b∈atoms, b.holds B (Sum.elim a z)

theorem pp_pull {L} {B : Structure L} {X Y : Type} {R : (X → B.D) → Prop} (h : PPDef B R)
    (f : X → Y) : PPDef B (fun v => R (v ∘ f)) := by
  obtain ⟨m,bs,h⟩ := h
  let g : X ⊕ Fin m → Y ⊕ Fin m := Sum.elim (Sum.inl ∘ f) Sum.inr
  have move (v : Y → B.D) (z : Fin m → B.D) (a : Atom L (X ⊕ Fin m)) :
      (a.map g).holds B (Sum.elim v z) ↔ a.holds B (Sum.elim (v ∘ f) z) := by
    have eq (j) : Sum.elim v z (g j) = Sum.elim (v ∘ f) z j := by cases j <;> rfl
    cases a with
    | rel r t => change B.rel r _ ↔ B.rel r _; rw [show (Sum.elim v z ∘ (g ∘ t)) = (Sum.elim (v ∘ f) z ∘ t) from funext (fun j => eq (t j))]
    | eq a b => change (_ = _) ↔ (_ = _); rw [eq a,eq b]
  refine ⟨m,bs.map (Atom.map g),?_⟩
  intro v; change R (v ∘ f) ↔ _; rw [h]; constructor
  · rintro ⟨z,hz⟩; refine ⟨z,?_⟩; intro a ha
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha; exact (move v z a).2 (hz a ma)
  · rintro ⟨z,hz⟩; exact ⟨z,fun a ma => (move v z a).1 (hz _ (List.mem_map.mpr ⟨a,ma,rfl⟩))⟩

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

inductive LinSym | pin (b : Bool) | zeroSum
def affineLang : Lang := ⟨LinSym,fun | .pin _ => 1 | .zeroSum => 3⟩
def affine : Structure affineLang where
  D := Bool
  rel | .pin b, v => v (0:Fin 1)=b
      | .zeroSum, v => (v (0:Fin 3) ^^ v (1:Fin 3) ^^ v (2:Fin 3)) = false
def NoConstruction {L} (B : Structure L) := ¬ Constructs B horn ∧ ¬ Constructs B affine

def supported {X : Type} (a b : X) {n : Nat} (R : (Fin n → Bool) → Prop) (v : Fin n → X) :=
  ∃ t, R t ∧ ∀ j, v j=chooseBit (t j) a b

def LocalDefinition {L G : Lang} (B : Structure L) (R : ∀ r : G.R, (Fin (G.ar r) → Bool) → Prop) :=
  ∃ a b : B.D, a≠b ∧ ∀ r, PPDef B (supported a b (R r))
def NoLocal {L} (B : Structure L) := ¬ LocalDefinition B (G:=hornLang) horn.rel ∧ ¬ LocalDefinition B (G:=affineLang) affine.rel

theorem local_power {L G : Lang} {B : Structure L} {R : ∀ r : G.R, (Fin (G.ar r) → Bool) → Prop}
    (loc : LocalDefinition B R) : Constructs B (⟨Bool,R⟩ : Structure G) := by
  classical
  obtain ⟨a,b,ne,pp⟩ := loc
  let S (r : G.R) (v : Fin (G.ar r) → Fin 1 → B.D) := supported a b (R r) (fun j => v j 0)
  refine ⟨1,by decide,S,fun r => pp_pull (pp r) (fun j => (j,(0:Fin 1))),?_,?_⟩
  · let bit (x : B.D) := decide (x=b)
    have back (j : Bool) : bit (chooseBit j a b)=j := by cases j <;> simp [bit,chooseBit,ne]
    refine ⟨⟨fun _ v => bit (v 0),?_⟩⟩
    intro r v hv; obtain ⟨u,hu,eq⟩ := hv
    apply Eq.mp _ hu; apply congrArg (R r); funext j
    exact (congrArg bit (eq j)).trans (back (u j)) |>.symm
  · exact ⟨⟨fun _ j _ => chooseBit j a b,fun r v h => ⟨v,h,fun _ => rfl⟩⟩⟩

theorem no_construction_local {L} {B : Structure L} (h : NoConstruction B) : NoLocal B :=
  ⟨fun l => h.1 (local_power l),fun l => h.2 (local_power l)⟩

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
  (Derives P I ⟨P.goal,fun j => (by have := j.isLt; have := P.nullary; omega : False).elim⟩ ↔ ¬ Nonempty (Hom I.model B.model))

def KK {L} (B : Structure L) := ∃ (n : Nat) (d : Nat → Tri B.model), 2≤n ∧
  (∀ j, j≤n → TP (d j)) ∧ (∀ x y z, d 0 () x y z=x) ∧ (∀ x y z, d n () x y z=z) ∧
  ∀ j, j<n → ∀ x y, (j%2=0 → d j () x y y=d (j+1) () x y y ∧ d j () x y x=d (j+1) () x y x) ∧
    (j%2=1 → d j () x x y=d (j+1) () x x y)

end Ordinary
end ConservativeCSP
