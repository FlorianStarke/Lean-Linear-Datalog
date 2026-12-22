module
public import KK.Statement

@[expose] public section
namespace KK
variable {σ : Sig} {A B I P : Model σ}
def Hom.comp (f : Hom A B) (e : Hom I A) : Hom I B :=
  ⟨fun i x => f.map i (e.map i x), fun r x hx => f.pres r _ (e.pres r x hx)⟩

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
  | unary (i : σ.S) (c : B.D i) (L : B.D i)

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
      | .unary _ _ L, x => (x (0 : Fin 1)).val = L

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

def Arrow (q : Bin B) (i) (a b : B.D i) := a ≠ b ∧ q i a b = b
def Contained (f g : Bin B) := ∀ i a b, Arrow f i a b → Arrow g i a b
def Moves (q : Bin B) := ∃ i a b, Arrow q i a b
def cap (f g : Bin B) : Bin B := fun i x y => f i x (g i x y)
theorem cap_pres {f g : Bin B} (fP : BP f) (gP : BP g) : BP (cap f g) :=
  fun r x y hx hy => fP r x _ hx (gP r x y hx hy)

def rev (f : Bin B) : Bin B := fun i x y => f i y x

def Diag (q : Bin B) := ∀ i x, q i x x = x
def Retr (q : Bin B) := ∀ i x y, q i x (q i x y) = q i x y
def PartialSL (q : Bin B) := Diag q ∧ Retr q ∧ ∀ i x y, q i (q i x y) x = q i x y
end KK
