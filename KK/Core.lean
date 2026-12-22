module
public import KK.CoreSpec
public import KK.Consequence
@[expose] public section
namespace KK.Ordinary
variable {L : Lang} {B C : Structure L}

/-- A smallest finite homomorphically equivalent template is a core.
A positive idempotent power of any endomorphism must fix every point. -/
theorem exists_core (B : Structure L) (finite : Finite B) : ∃ C, CoreOf C B := by
  let P (n : Nat) := ∃ C : Structure L, ∃ e : Enumerated C.D,
    (listing e).length = n ∧ Nonempty (Hom C.model B.model) ∧ Nonempty (Hom B.model C.model)
  let ident : Hom B.model B.model := ⟨fun _ x => x,fun _ _ h => h⟩
  obtain ⟨_,⟨C,e,rfl,⟨u⟩,⟨v⟩⟩,least⟩ := minimum id P
    (x:=(listing finite.1).length) ⟨B,finite.1,rfl,⟨ident⟩,⟨ident⟩⟩
  refine ⟨C,⟨e,finite.2⟩,?_,⟨u⟩,⟨v⟩⟩
  intro f
  let g (n : Nat) : Hom C.model C.model :=
    ⟨it f.map n,by
      intro r x hx
      induction n with
      | zero => exact hx
      | succ n ih => exact f.pres r _ ih⟩
  obtain ⟨n,pos,stable⟩ := stable_power (D:=C.model.D) ⟨[()],by intro i; cases i; simp⟩ (fun _ => e) f.map
  let p (x : C.D) := (g n).map () x = x
  let U : Structure L := ⟨{x // p x},fun r xs => C.rel r (fun j => (xs j).val)⟩
  let inc : Hom U.model C.model := ⟨fun _ x => x.val,fun _ _ h => h⟩
  let ret : Hom C.model U.model := ⟨fun _ x => ⟨(g n).map () x,stable () x⟩,
    fun r x h => (g n).pres r x h⟩
  have bound : (listing e).length ≤ (listing (enum_sub e p)).length :=
    least _ ⟨U,enum_sub e p,rfl,⟨u.comp inc⟩,⟨ret.comp v⟩⟩
  have full (x : C.D) : it f.map n () x = x := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_ge bound (card_proper e p ⟨x,ne⟩)
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨g k,?_,full⟩
    intro x
    exact (it_add f.map k 1 () x).symm.trans (full x)

/-- A chain on a homomorphically equivalent structure gives a weak
chain on the original template. Only the endpoint diagonal changes. -/
def pull (c : Chain C.model) (u : Hom C.model B.model) (v : Hom B.model C.model) :
    WeakChain B.model where
  n := c.n
  len := c.len
  d := fun j i x y z => u.map i (c.d (min j c.n) i (v.map i x) (v.map i y) (v.map i z))
  e := (u.comp v).map
  poly := fun j r x y z hx hy hz => u.pres r _ (c.poly _ r _ _ _
    (v.pres r x hx) (v.pres r y hy) (v.pres r z hz))
  first := by intro i x y z; simp only [Nat.zero_min,c.first]; rfl
  last := by intro i x y z; simp only [Nat.min_self,c.last]; rfl
  even := by
    intro j lt ev i x y
    simp only [Nat.min_eq_left (Nat.le_of_lt lt),Nat.min_eq_left (show j+1 ≤ c.n from lt)]
    have h := c.even j lt ev i (v.map i x) (v.map i y)
    exact ⟨congrArg (u.map i) h.1,congrArg (u.map i) h.2⟩
  odd := by
    intro j lt od i x y
    simp only [Nat.min_eq_left (Nat.le_of_lt lt),Nat.min_eq_left (show j+1 ≤ c.n from lt)]
    exact congrArg (u.map i) (c.odd j lt od i (v.map i x) (v.map i y))
  pad := by intro j h; simp only [Nat.min_eq_right (Nat.le_of_lt h),Nat.min_self]

theorem on_every_core (hc : CoreOf C B) (h : CoreChain B) : Nonempty (Chain C.model) := by
  obtain ⟨_,core,⟨u⟩,⟨v⟩⟩ := hc
  obtain ⟨D,⟨_,_,⟨a⟩,⟨b⟩⟩,⟨c⟩⟩ := h
  let r := v.comp a
  let e := b.comp u
  obtain ⟨g,undo,_⟩ := core (r.comp e)
  let p := g.comp r
  have pe (i) (x : C.model.D i) : p.map i (e.map i x) = x := by cases i; exact undo x
  let d : Nat → Tri C.model := fun j i x y z =>
    p.map i (c.d j i (e.map i x) (e.map i y) (e.map i z))
  refine ⟨⟨c.n,c.len,d,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j r x y z hx hy hz
    exact p.pres r _ (c.poly j r _ _ _ (e.pres r x hx) (e.pres r y hy) (e.pres r z hz))
  · intro j i x; unfold d; rw [c.idem j i,pe]
  · intro i x y z; simp only [d,c.first,pe]
  · intro i x y z; simp only [d,c.last,pe]
  · intro j lt ev i x y
    have l := c.even j lt ev i (e.map i x) (e.map i y)
    exact ⟨congrArg (p.map i) l.1,congrArg (p.map i) l.2⟩
  · intro j lt od i x y
    exact congrArg (p.map i) (c.odd j lt od i (e.map i x) (e.map i y))
end KK.Ordinary
