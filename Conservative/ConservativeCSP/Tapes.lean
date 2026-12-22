import ConservativeCSP.Relations
/-! An interval presentation of path tests. Each leaf holds a bag and the facts
of the input supported in it. Concatenation glues consecutive assignments on
their common live variables. Bounds count bag size, i.e. pathwidth plus one. -/
namespace ConservativeCSP
variable {σ : Sig} {I B : Model σ}

abbrev Var (I : Model σ) := Sigma I.D
abbrev Assignment (I B : Model σ) := ∀ i, I.D i → B.D i
def Agree (l : List (Var I)) (f g : Assignment I B) := ∀ i x, ⟨i,x⟩ ∈ l → f i x = g i x
def Local (l : List (Var I)) (f : Assignment I B) := ∀ r x, I.rel r x →
  (∀ j, (⟨σ.ty r j,x j⟩ : Var I) ∈ l) → B.rel r (fun j => f _ (x j))

inductive Tape (X : Type) | bag (l : List X) | seq (u v : Tape X)
namespace Tape
variable {X Y : Type}
def bound (w : Nat) : Tape X → Prop
  | .bag l => l.length ≤ w
  | .seq u v => u.bound w ∧ v.bound w
def subst (F : List X → Tape Y) : Tape X → Tape Y
  | .bag l => F l
  | .seq u v => .seq (u.subst F) (v.subst F)
def bags (F : List X → List Y) (t : Tape X) := t.subst (fun l => .bag (F l))
theorem bound_subst {w k} {t : Tape X} {F : List X → Tape Y}
    (h : t.bound w) (step : ∀ l, l.length ≤ w → (F l).bound k) : (t.subst F).bound k := by
  induction t with
  | bag l => exact step l h
  | seq u v a b => exact ⟨a h.1,b h.2⟩

def Run {Q : Type} (R : List X → Q → Q → Prop) : Tape X → Q → Q → Prop
  | .bag l, f, g => R l f g
  | .seq u v, f, g => ∃ a, u.Run R f a ∧ v.Run R a g

theorem transport {Q Q' : Type} {R : List X → Q → Q → Prop} {R' : List Y → Q' → Q' → Prop}
    (F : List X → Tape Y) (project : Q' → Q)
    (step : ∀ l f g, (F l).Run R' f g → R l (project f) (project g))
    (t : Tape X) {f g} (h : (t.subst F).Run R' f g) : t.Run R (project f) (project g) := by
  induction t generalizing f g with
  | bag l => exact step l f g h
  | seq u v a b =>
    obtain ⟨z,p,q⟩ := h
    exact ⟨project z,a p,b q⟩

theorem invariant {Q} {R : List X → Q → Q → Prop} {t : Tape X} {K : Q → Prop}
    (step : ∀ l f g, R l f g → K f → K g) {f g} (h : t.Run R f g) : K f → K g := by
  induction t generalizing f g with
  | bag l => exact step l f g h
  | seq u v a b => obtain ⟨z,p,q⟩ := h; exact fun h => b q (a p h)

theorem transportInv {Q Q' : Type} {R : List X → Q → Q → Prop} {R' : List Y → Q' → Q' → Prop}
    (F : List X → Tape Y) (proj : Q' → Q) (K : Q' → Prop)
    (step : ∀ l f g, (F l).Run R' f g → K f → K g ∧ R l (proj f) (proj g))
    (t : Tape X) {f g} (h : (t.subst F).Run R' f g) (k : K f) :
    K g ∧ t.Run R (proj f) (proj g) := by
  induction t generalizing f g with
  | bag l => exact step l f g h k
  | seq u v a b =>
    obtain ⟨z,p,q⟩ := h
    obtain ⟨k',p'⟩ := a p k
    obtain ⟨k'',q'⟩ := b q k'
    exact ⟨k'',proj z,p',q'⟩
end Tape

def BagRel (I B : Model σ) (l : List (Var I)) (f g : Assignment I B) :=
  Local l f ∧ Agree l f g
abbrev Runs (I B : Model σ) (t : Tape (Var I)) := t.Run (BagRel I B)
def Passes (I B : Model σ) (k : Nat) := ∀ t : Tape (Var I), t.bound k → ∃ f g, Runs I B t f g
def Enumerated (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs
def Dual (B : Model σ) (k : Nat) := ∀ I : Model σ, Enumerated (Var I) →
  Passes I B k → Nonempty (Hom I B)
def Bounded (B : Model σ) := ∃ k, Dual B k

theorem solution_passes (w : Hom I B) (k) : Passes I B k := by
  intro t ht
  refine ⟨w.map,w.map,?_⟩
  induction t with
  | bag l => exact ⟨fun r x hx _ => w.pres r x hx,fun _ _ _ => rfl⟩
  | seq u v a b => exact ⟨w.map,a ht.1,b ht.2⟩

theorem agree_trans {l : List (Var I)} {a b c : Assignment I B} (h : Agree l a b) (g : Agree l b c) :
    Agree l a c := fun i x hx => (h i x hx).trans (g i x hx)

def Replacement.applyMap (G : Replacement I B) (f : Assignment I B) : Assignment I B :=
  fun i x => G.map i x (f i x)

theorem Replacement.local (G : Replacement I B) {l} {f : Assignment I B} (h : Local l f) :
    Local l (G.applyMap f) := fun r x hx inside => G.pres r x _ hx (h r x hx inside)

/-- Enlarging every bag by a fixed interface allows it to be kept as a parameter. -/
theorem holdInterface (u : Tape (Var I)) (l : List (Var I)) (root : Var I) (mem : root∈l) {f g : Assignment I B}
    (run : Runs I B (u.bags (fun b => l ++ b)) f g) :
    Agree l f g ∧ Runs I B (u.bags (fun b => root::b)) f g := by
  induction u generalizing f g with
  | bag b =>
    obtain ⟨loc,eq⟩ := run
    have incl {v : Var I} (h : v∈root::b) : v∈l++b := by
      rcases List.mem_cons.mp h with rfl | m
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ m
    exact ⟨fun i x hx => eq i x (List.mem_append_left _ hx),
      fun r x hx inside => loc r x hx (fun j => incl (inside j)),fun i x hx => eq i x (incl hx)⟩
  | seq s t a b =>
    obtain ⟨v,p,q⟩ := run
    obtain ⟨h,p'⟩ := a p
    obtain ⟨k,q'⟩ := b q
    exact ⟨agree_trans h k,v,p',q'⟩

/-- A rooted test certifies a property of the initial assignment of any run. -/
structure Guard (I B : Model σ) (w : Nat) (root : Var I) (K : Assignment I B → Prop) where
  test : Tape (Var I)
  small : test.bound w
  forces : ∀ f g, Runs I B (test.bags (fun b => root::b)) f g → K f

/-- Insert one rooted test per live variable, holding the whole outer bag throughout. -/
theorem guardBag (w k : Nat) (K : (v : Var I) → B.D v.1 → Prop)
    (cert : ∀ v, Guard I B w v (fun f => K v (f v.1 v.2))) (l : List (Var I)) (hl : l.length ≤ k) :
    ∃ t : Tape (Var I), t.bound (k+w) ∧ ∀ f g, Runs I B t f g →
      BagRel I B l f g ∧ ∀ v ∈ l, K v (f v.1 v.2) := by
  have aux (vs : List (Var I)) (contained : ∀ v ∈ vs, v ∈ l) :
      ∃ t : Tape (Var I), t.bound (k+w) ∧ ∀ f g, Runs I B t f g →
        BagRel I B l f g ∧ ∀ v ∈ vs, K v (f v.1 v.2) := by
    induction vs with
    | nil =>
      exact ⟨.bag l, Nat.le_trans hl (Nat.le_add_right ..),fun _ _ h => ⟨h,by simp⟩⟩
    | cons v vs ih =>
      obtain ⟨t,ht,good⟩ := ih (fun x hx => contained x (.tail _ hx))
      let a := (cert v).test.bags (fun b => l ++ b)
      have ha : a.bound (k+w) := Tape.bound_subst (cert v).small (fun b hb => by
        change (l ++ b).length ≤ _; simp; omega)
      refine ⟨.seq a t,⟨ha,ht⟩,?_⟩
      intro f g h
      obtain ⟨z,run,rest⟩ := h
      obtain ⟨eq,raw⟩ := holdInterface (cert v).test l v (contained v (.head _)) run
      obtain ⟨⟨loc,eq'⟩,ks⟩ := good z g rest
      have loc' : Local l f := by
        intro r x hx inside
        have h := loc r x hx inside
        have e : (fun j => f _ (x j)) = (fun j => z _ (x j)) := funext (fun j => eq _ _ (inside j))
        rwa [e]
      refine ⟨⟨loc',agree_trans eq eq'⟩,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (cert x).forces f z raw
      · rw [eq _ _ (contained x (.tail _ hx))]; exact ks x hx
  exact aux l (fun _ h => h)
end ConservativeCSP
