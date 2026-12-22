import Std
/-! Many-sorted relations, replacements, and the relational signature of the lift.
Position types are finite ordinals, also for relations of arity zero. -/
namespace ConservativeCSP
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

def Hom.comp (f : Hom A B) (e : Hom I A) : Hom I B :=
  ⟨fun i x => f.map i (e.map i x), fun r x hx => f.pres r _ (e.pres r x hx)⟩

abbrev Op (B : Model σ) (K : Type) := ∀ i, (K → B.D i) → B.D i
def Pres {K : Type} (f : Op B K) : Prop :=
  ∀ r (a : K → Tuple B.D r), (∀ k, B.rel r (a k)) →
    B.rel r (fun j => f _ (fun k => a k j))
def Cons {K : Type} (f : Op B K) : Prop := ∀ i a, ∃ k, f i a = a k

structure Replacement (I B : Model σ) where
  map : ∀ i, I.D i → B.D i → B.D i
  pres : ∀ r x b, I.rel r x → B.rel r b → B.rel r (fun j => map _ (x j) (b j))

def Replacement.id : Replacement I B :=
  ⟨fun _ _ b => b, fun _ _ _ _ hb => hb⟩

def Replacement.comp (g f : Replacement I B) : Replacement I B :=
  ⟨fun i x b => g.map i x (f.map i x b), fun r x b hx hb =>
    g.pres r x _ hx (f.pres r x b hx hb)⟩

def Replacement.act (f : Replacement I B) (e : Hom P I) (w : Hom P B) : Hom P B :=
  ⟨fun i x => f.map i (e.map i x) (w.map i x), fun r x hx =>
    f.pres r _ _ (e.pres r x hx) (w.pres r x hx)⟩

abbrev Bin (B : Model σ) := ∀ i, B.D i → B.D i → B.D i
def BP (q : Bin B) : Prop := ∀ r a b, B.rel r a → B.rel r b →
  B.rel r (fun j => q _ (a j) (b j))
def BC (q : Bin B) : Prop := ∀ i a b, q i a b = a ∨ q i a b = b
def Row (q : Bin B) (i) (c d : B.D i) := ∃ a, q i c a = d

def induced {q : Bin B} (hp : BP q) (w : Hom I B) : Replacement I B :=
  ⟨fun i x c => q i c (w.map i x), fun r x a hx ha => hp r a _ ha (w.pres r x hx)⟩

@[simp] theorem induced_natural {q : Bin B} (hp : BP q) (w : Hom I B) (e : Hom P I)
    (i) (x : P.D i) (c : B.D i) :
    (induced hp (w.comp e)).map i x c = (induced hp w).map i (e.map i x) c := rfl

structure Step (I B : Model σ) (q : Bin B) extends Replacement I B where
  allowed : ∀ i x c, Row q i c (map i x c)

def inducedStep {q : Bin B} (hp : BP q) (w : Hom I B) : Step I B q :=
  ⟨induced hp w, fun i x _ => ⟨w.map i x, rfl⟩⟩

/-- All fresh unary symbols are present even when their input tables are empty. -/
inductive LiftSym (B : Model σ) where
  | tag (r : σ.R) (c : Tuple B.D r) (hc : B.rel r c)
  | unary (i : σ.S) (c : B.D i) (L : B.D i → Prop)

def liftSig (B : Model σ) : Sig where
  S := Sigma B.D
  R := LiftSym B
  ar | .tag r _ _ => σ.ar r | .unary .. => 1
  ty | .tag r c _, j => ⟨σ.ty r j, c j⟩ | .unary i c _, _ => ⟨i,c⟩

def liftInput (B I : Model σ) : Model (liftSig B) where
  D := fun p => I.D p.1
  rel | .tag r _ _, x => I.rel r x | .unary .., _ => False

def liftTarget (q : Bin B) : Model (liftSig B) where
  D := fun p => { d : B.D p.1 // Row q p.1 p.2 d }
  rel | .tag r _ _, x => B.rel r (fun j => (x j).val)
      | .unary _ _ L, x => L (x (0 : Fin 1)).val

def Step.toHom {q : Bin B} (w : Step I B q) : Hom (liftInput B I) (liftTarget q) where
  map := fun ⟨i,c⟩ x => ⟨w.map i x c, w.allowed i x c⟩
  pres := by
    intro r x hx
    cases r with
    | tag r c hc => exact w.pres r x c hx hc
    | unary => exact False.elim hx

def Step.ofHom {q : Bin B} (w : Hom (liftInput B I) (liftTarget q)) : Step I B q where
  map := fun i x c => (w.map ⟨i,c⟩ x).val
  allowed := fun i x c => (w.map ⟨i,c⟩ x).property
  pres := fun r x c hx hc => w.pres (.tag r c hc) x hx

@[simp] theorem Step.roundTrip {q : Bin B} (w : Step I B q) : ofHom w.toHom = w := rfl
@[simp] theorem Step.homRoundTrip {q : Bin B} (w : Hom (liftInput B I) (liftTarget q)) :
    (ofHom w).toHom = w := by cases w; rfl

theorem restrictLift {K} {f : Op B K} (hp : Pres f) (hc : Cons f) (q : Bin B) :
    ∃ g : Op (liftTarget q) K, Pres g ∧ Cons g ∧
      ∀ p xs, (g p xs).val = f p.1 (fun k => (xs k).val) := by
  let g : Op (liftTarget q) K := fun p xs =>
    ⟨f p.1 (fun k => (xs k).val), by
      obtain ⟨k,h⟩ := hc p.1 (fun k => (xs k).val)
      rw [h]; exact (xs k).property⟩
  refine ⟨g, ?_, ?_, fun _ _ => rfl⟩
  · intro r ts ht
    cases r with
    | tag r c h => exact hp r (fun k j => (ts k j).val) ht
    | unary i c L =>
      obtain ⟨k,h⟩ := hc i (fun k => (ts k (0 : Fin 1)).val)
      change L (f i _)
      rw [h]; exact ht k
  · intro p xs
    obtain ⟨k,h⟩ := hc p.1 (fun k => (xs k).val)
    exact ⟨k, Subtype.ext h⟩

end ConservativeCSP
