import Std
/-! Running example (sec:digraph). Least derivability for the displayed linear Datalog rules,
and its equivalence with failure of a list homomorphism on arbitrary inputs. -/
namespace ConservativeCSP.FourVertex
inductive Colour | zero | one | two | three deriving DecidableEq
open Colour
def lowBit : Bool → Colour | false => zero | true => one
def Edge : Colour → Colour → Prop
  | zero, zero | one, one => False
  | two, zero | two, one | three, zero | three, one | three, two => False
  | _, _ => True

structure Input (V : Type) where
  arc : V → V → Prop
  /-- An atom for the list whose characteristic predicate is L. -/
  list : (Colour → Prop) → V → Prop

variable {V : Type} (I : Input V)
def Forbid (c : Colour) (x : V) := ∃ L, I.list L x ∧ ¬ L c
def Active (x : V) := (∃ y, I.arc x y ∨ I.arc y x) ∨ ∃ L, I.list L x
def Solution (f : V → Colour) := (∀ x y, I.arc x y → Edge (f x) (f y)) ∧
  ∀ x L, I.list L x → L (f x)
inductive Reach : V → V → Prop where
  | refl (x) : Reach x x
  | step {x y z} : Reach x y → I.arc y z → Reach x z
def HighBlocked (x : V) := ∃ z, Reach I x z ∧ Forbid I three z
def Core (x : V) := ∃ y, Reach I x y ∧ Forbid I two y ∧ HighBlocked I y

theorem reach_trans {a b d} (h : Reach I a b) (g : Reach I b d) : Reach I a d := by
  induction g with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem reach_active {x y} (r : Reach I x y) (hy : Active I y) : Active I x := by
  induction r with
  | refl => exact hy
  | step _ e ih => exact ih (.inl ⟨_, .inl e⟩)

theorem core_active {x} (h : Core I x) : Active I x := by
  obtain ⟨y,r,⟨L,hL,_⟩,_⟩ := h
  exact reach_active I r (.inr ⟨L,hL⟩)

inductive State (V : Type)
  | A (p : Bool) (s x y : V) | B (p : Bool) (s x y : V)
  | P (p : Bool) (s x : V) | goal

inductive Derives : State V → Prop where
  | seed {s} : Active I s → Derives (.A false s s s)
  | aStep {p s x y z} : Derives (.A p s x y) → I.arc y z → Derives (.A p s x z)
  | turn {p s x y} : Derives (.A p s x y) → Forbid I two y → Derives (.B p s x y)
  | bStep {p s x y z} : Derives (.B p s x y) → I.arc y z → Derives (.B p s x z)
  | certify {p s x z} : Derives (.B p s x z) → Forbid I three z → Derives (.P p s x)
  | fwd {p s x y} : Derives (.P p s x) → I.arc x y → Derives (.A (!p) s y y)
  | back {p s x y} : Derives (.P p s x) → I.arc y x → Derives (.A (!p) s y y)
  | odd {s} : Derives (.P true s s) → Derives .goal
  | conflict {p s x c} : Derives (.P p s x) → Forbid I (lowBit (!c)) s →
                         Forbid I (lowBit (c ^^ p)) x → Derives .goal

inductive Walk : Bool → V → V → Prop where
  | nil {s} : Core I s → Walk false s s
  | snoc {p s x y} : Walk p s x → (I.arc x y ∨ I.arc y x) → Core I y → Walk (!p) s y

theorem certify_core {p s x} (seed : Derives I (.A p s x x)) (h : Core I x) :
    Derives I (.P p s x) := by
  obtain ⟨y,r,hy,z,t,hz⟩ := h
  have ha {u} (w : Reach I x u) : Derives I (.A p s x u) := by
    induction w with
    | refl => exact seed
    | step _ e ih => exact .aStep ih e
  have hb {u} (w : Reach I y u) : Derives I (.B p s x u) := by
    induction w with
    | refl => exact .turn (ha r) hy
    | step _ e ih => exact .bStep ih e
  exact .certify (hb t) hz

theorem walk_derives {p s x} (w : Walk I p s x) : Derives I (.P p s x) := by
  induction w with
  | nil h => exact certify_core I (.seed (core_active I h)) h
  | snoc _ e h ih =>
    cases e with
    | inl e => exact certify_core I (.fwd ih e) h
    | inr e => exact certify_core I (.back ih e) h

theorem after_three {f} (sol : Solution I f) {x z} (r : Reach I x z) (h : f x = three) :
    f z = three := by
  induction r with
  | refl => exact h
  | step _ e ih =>
    have t := sol.1 _ _ e
    rw [ih] at t
    cases hz : f _ <;> simp_all [Edge]

theorem after_high {f} (sol : Solution I f) {x z} (r : Reach I x z)
    (h : f x = two ∨ f x = three) : f z = two ∨ f z = three := by
  induction r with
  | refl => exact h
  | @step y z _ e ih =>
    have t := sol.1 _ _ e
    rcases ih with a | a <;> rw [a] at t <;> cases hz : f z <;> simp_all [Edge]

theorem allowed {f} (sol : Solution I f) {x a} (e : f x = a) : ¬ Forbid I a x := by
  intro ⟨L,h,b⟩; exact b (e ▸ sol.2 x L h)

theorem core_low {f} (sol : Solution I f) {x} (hc : Core I x) : ∃ c, f x = lowBit c := by
  obtain ⟨y,r,h2,z,t,h3⟩ := hc
  have noHigh (h : f x = two ∨ f x = three) : False := by
    rcases after_high I sol r h with h | h
    · exact allowed I sol h h2
    · exact allowed I sol (after_three I sol t h) h3
  cases h : f x with
  | zero => exact ⟨false,rfl⟩
  | one => exact ⟨true,rfl⟩
  | two => exact (noHigh (.inl h)).elim
  | three => exact (noHigh (.inr h)).elim

def Origin (p : Bool) (s x : V) := (p = false ∧ s = x) ∨
  ∃ q y, p = !q ∧ Walk I q s y ∧ (I.arc y x ∨ I.arc x y)
def advance {p s x} (o : Origin I p s x) (h : Core I x) : Walk I p s x := by
  rcases o with ⟨rfl,rfl⟩ | ⟨q,y,rfl,w,e⟩
  · exact .nil h
  · exact .snoc w e h

theorem parity {f} (sol : Solution I f) {p s x} (w : Walk I p s x) :
    ∃ c, f s = lowBit c ∧ f x = lowBit (c ^^ p) := by
  induction w with
  | nil h =>
    obtain ⟨b,hb⟩ := core_low I sol h
    exact ⟨b,hb,by simpa using hb⟩
  | @snoc p s x y _ e h ih =>
    obtain ⟨c,hs,hx⟩ := ih
    obtain ⟨d,hd⟩ := core_low I sol h
    refine ⟨c,hs,?_⟩
    rcases e with e | e <;> have t := sol.1 _ _ e <;>
      rw [hx, hd] at t <;> cases c <;> cases d <;> cases p <;> simp_all [lowBit,Edge]

def Meaning : State V → Prop
  | .A p s x y => Origin I p s x ∧ Reach I x y
  | .B p s x z => Origin I p s x ∧ ∃ y, Reach I x y ∧ Forbid I two y ∧ Reach I y z
  | .P p s x => Walk I p s x
  | .goal => ¬ ∃ f, Solution I f

theorem sound {st} (h : Derives I st) : Meaning I st := by
  induction h with
  | seed => exact ⟨.inl ⟨rfl,rfl⟩, .refl _⟩
  | aStep _ e ih => exact ⟨ih.1,.step ih.2 e⟩
  | turn _ h ih => exact ⟨ih.1,_,ih.2,h,.refl _⟩
  | bStep _ e ih =>
    obtain ⟨o,y,r,h,t⟩ := ih
    exact ⟨o,y,r,h,.step t e⟩
  | certify _ h ih =>
    obtain ⟨o,y,r,f,t⟩ := ih
    exact advance I o ⟨y,r,f,_,t,h⟩
  | fwd _ e ih => exact ⟨.inr ⟨_,_,rfl,ih,.inl e⟩,.refl _⟩
  | back _ e ih => exact ⟨.inr ⟨_,_,rfl,ih,.inr e⟩,.refl _⟩
  | odd _ ih =>
    intro ⟨f,sol⟩
    obtain ⟨c,a,b⟩ := parity I sol ih
    cases c <;> simp_all [lowBit]
  | @conflict p s x c _ hs hx ih =>
    intro ⟨f,sol⟩
    obtain ⟨b,eb,ep⟩ := parity I sol ih
    by_cases h : b = c
    · subst b; exact allowed I sol ep hx
    · have h' : b = !c := by cases b <;> cases c <;> simp_all
      exact allowed I sol (h' ▸ eb) hs

theorem walk_end {p s x} (w : Walk I p s x) : Core I x := by cases w <;> assumption
theorem walk_start {p s x} (w : Walk I p s x) : Core I s := by induction w <;> assumption

theorem join {p q s x y} (a : Walk I p s x) (b : Walk I q x y) : Walk I (p ^^ q) s y := by
  induction b with
  | nil => simpa using a
  | @snoc q x z y _ e h ih =>
    simpa [Bool.xor_not] using Walk.snoc (ih a) e h

theorem reverse {p s x} (a : Walk I p s x) : Walk I p x s := by
  induction a with
  | nil h => exact .nil h
  | @snoc p s x y w e h ih =>
    have st : Walk I true y x := .snoc (.nil h) e.symm (walk_end I w)
    simpa using join I st ih

/-- Each component is rooted once. Excluding Boolean colours at any of its
vertices leaves a consistent choice of colour at its root. -/
theorem boolean_assignment (ok : ¬ Derives I .goal) :
    ∃ b : V → Bool,
      (∀ x, Core I x → ¬ Forbid I (lowBit (b x)) x) ∧
      ∀ x y, Core I x → Core I y → I.arc x y → b y = !(b x) := by
  classical
  let comp (x y : V) := ∃ p, Walk I p x y
  have componentEq {x y} (h : comp x y) : comp x = comp y := by
    obtain ⟨p,w⟩ := h
    funext z; apply propext; constructor
    · rintro ⟨q,t⟩; exact ⟨_,join I (reverse I w) t⟩
    · rintro ⟨q,t⟩; exact ⟨_,join I w t⟩
  let root (C : V → Prop) (h : ∃ r, C r) := Classical.choose h
  have ex (x) (h : Core I x) : ∃ r, comp x r := ⟨x,false,.nil h⟩
  let rep (x) (h : Core I x) := root (comp x) (ex x h)
  have link (x) (h : Core I x) : comp x (rep x h) := Classical.choose_spec (ex x h)
  let phase (x) (h : Core I x) := Classical.choose (link x h)
  have walk (x) (h : Core I x) : Walk I (phase x h) (rep x h) x :=
    reverse I (Classical.choose_spec (link x h))
  have same {x y} (hx : Core I x) (hy : Core I y) (w : comp x y) : rep x hx = rep y hy := by
    dsimp [rep]; congr 1; exact componentEq w
  have unique {s x p q} (a : Walk I p s x) (b : Walk I q s x) : p = q := by
    have d := walk_derives I (join I a (reverse I b))
    cases p <;> cases q <;> first | rfl | exact False.elim (ok (.odd d))
  let bad (s : V) (c : Bool) := ∃ x p, Walk I p s x ∧ Forbid I (lowBit (c ^^ p)) x
  have chooseColour (s : V) : ¬ bad s false ∨ ¬ bad s true := by
    by_cases h : bad s false
    · right; rintro ⟨y,q,wy,fy⟩
      obtain ⟨x,p,wx,fx⟩ := h
      have d := walk_derives I (join I (reverse I wx) wy)
      apply ok
      cases p <;> cases q <;> first
        | exact Derives.conflict (c := false) d fx fy
        | exact Derives.conflict (c := true) d fx fy
    · exact .inl h
  let col (s : V) := if bad s false then true else false
  have good (s : V) : ¬ bad s (col s) := by
    dsimp [col]; split <;> grind
  let b (x : V) := if h : Core I x then col (rep x h) ^^ phase x h else false
  refine ⟨b, ?_, ?_⟩
  · intro x h hf; simp [b,h] at hf
    exact good (rep x h) ⟨x,phase x h,walk x h,hf⟩
  · intro x y hx hy e
    have step : Walk I true x y := .snoc (.nil hx) (.inl e) hy
    have rr := same hx hy ⟨true,step⟩
    have a := join I (walk x hx) step
    rw [rr] at a
    have ph := unique (walk y hy) a
    simp [b,hx,hy,rr,ph]

theorem high_back {x y} (e : I.arc x y) (h : HighBlocked I y) : HighBlocked I x := by
  obtain ⟨z,t,h⟩ := h
  exact ⟨z,reach_trans I (.step (.refl _) e) t,h⟩
theorem core_back {x y} (e : I.arc x y) (h : Core I y) : Core I x := by
  obtain ⟨z,t,h⟩ := h
  exact ⟨z,reach_trans I (.step (.refl _) e) t,h⟩
theorem core_high {x} (h : Core I x) : HighBlocked I x := by
  obtain ⟨y,t,_,z,r,h⟩ := h
  exact ⟨z,reach_trans I t r,h⟩

theorem program_correct : Derives I .goal ↔ ¬ ∃ f, Solution I f := by
  classical
  refine ⟨fun h => sound I h, ?_⟩
  intro unsat
  apply Classical.byContradiction
  intro ok
  obtain ⟨b,lists,par⟩ := boolean_assignment I ok
  let f (x) := if Core I x then lowBit (b x) else if HighBlocked I x then two else three
  apply unsat
  refine ⟨f,?_,?_⟩
  · intro x y e
    have h1 := core_back I e
    have h2 := high_back I e
    have hb := par x y
    have hxC := core_high I (x := x)
    have hyC := core_high I (x := y)
    by_cases cx : Core I x <;> by_cases cy : Core I y <;>
      by_cases hx : HighBlocked I x <;> by_cases hy : HighBlocked I y <;>
      simp_all [f,Edge] <;> cases b x <;> simp [lowBit]
  · intro x L hl
    by_cases cx : Core I x
    · change L (if _ then _ else _); simp [cx]
      exact Classical.byContradiction (fun h => lists x cx ⟨L,hl,h⟩)
    · by_cases hx : HighBlocked I x
      · simp [f,cx,hx]; exact Classical.byContradiction (fun h => cx ⟨x,.refl _,⟨L,hl,h⟩,hx⟩)
      · simp [f,cx,hx]; exact Classical.byContradiction (fun h => hx ⟨x,.refl _,⟨L,hl,h⟩⟩)
end ConservativeCSP.FourVertex
