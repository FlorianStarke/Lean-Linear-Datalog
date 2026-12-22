module
public import KK.Readout
public import KK.Symmetric
/-! Preservation of the Hagemann–Mitschke identities through the search
recursion, including the one-sorted encoding of every query template. -/
@[expose] public section
namespace KK
variable {σ : Sig} {B : Model σ}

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
theorem hm_typed {L} {C : Structure L} (h : HM C) : Nonempty (HMChain C.model) := by
  obtain ⟨m,f,pos,hp,first,step,last⟩ := h
  let a (j) := max 1 (min j m)
  have low (j) : 1 ≤ a j := Nat.le_max_left _ _
  have high (j) : a j ≤ m := Nat.max_le.mpr ⟨pos,Nat.min_le_right _ _⟩
  have eq (j) (l : 1 ≤ j) (u : j ≤ m) : a j = j := by unfold a; omega
  have idem (j) (l : 1 ≤ j) (u : j ≤ m) (x : C.D) : f j () x x x = x := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j = 0
      · subst j; exact first x x
      · exact (step j (by omega) u x x).symm.trans (ih (by omega) (by omega))
  refine ⟨⟨m,pos,fun j => f (a j),fun j => hp _ (low j) (high j),?_,?_,?_,?_⟩⟩
  · intro j i x; cases i; exact idem _ (low j) (high j) x
  · intro i x y; cases i; simp only [eq 1 (by decide) pos]; exact first x y
  · intro j l u i x y; cases i
    simp only [eq j l (by omega),eq (j+1) (by omega) u]; exact step j l u x y
  · intro i x y; cases i; simp only [eq m pos (Nat.le_refl _)]; exact last x y

namespace HMChain
def named (h : HMChain B) : HMChain (Select.named B) where
  m := h.m
  pos := h.pos
  h := h.h
  poly := by
    intro j r x y z hx hy hz
    cases r with
    | inl r => exact h.poly j r x y z hx hy hz
    | inr a =>
      let o : Fin 1 := 0
      change x o = a.2 at hx
      change y o = a.2 at hy
      change z o = a.2 at hz
      change h.h j a.1 (x o) (y o) (z o) = a.2
      rw [hx,hy,hz,h.idem j a.1]
  idem := h.idem
  first := h.first
  link := h.link
  last := h.last

def lift (h : HMChain B) {q : Bin B} (hp : BP q) (hr : Retr q) : HMChain (liftTarget q) where
  m := h.m
  pos := h.pos
  h := fun j => retractTri q (h.h j)
  poly := by
    intro j r x y z hx hy hz
    cases r with
    | tag r a ha => exact hp r a _ ha (h.poly j r _ _ _ hx hy hz)
    | unary i a b =>
      let o : Fin 1 := 0
      change (x o).val = b at hx
      change (y o).val = b at hy
      change (z o).val = b at hz
      change q i a (h.h j i (x o).val (y o).val (z o).val) = b
      rw [← hx] at hy hz ⊢
      rw [hy,hz,h.idem j i]
      exact row_fixed hr (x o).property
  idem := fun j p x => Subtype.ext ((congrArg (q p.1 p.2) (h.idem j p.1 x.val)).trans
    (row_fixed hr x.property))
  first := fun p x y => Subtype.ext ((congrArg (q p.1 p.2) (h.first p.1 x.val y.val)).trans
    (row_fixed hr x.property))
  link := fun j l u p x y => Subtype.ext (congrArg (q p.1 p.2) (h.link j l u p.1 x.val y.val))
  last := fun p x y => Subtype.ext ((congrArg (q p.1 p.2) (h.last p.1 x.val y.val)).trans
    (row_fixed hr y.property))

def restricted (T : Template) (s) (h : HMChain T.B) : HMChain (T.reduced s) where
  m := h.m
  pos := h.pos
  h := fun j => T.transformTri s _ (h.poly j)
  poly := fun j p _ _ _ hx hy hz => ⟨hx.1,hx.1 _ (h.poly j p.1 _ _ _ hx.2 hy.2 hz.2)⟩
  idem := fun j p x => Subtype.ext ((congrArg p.2.val.2 (h.idem j p.1 x.val)).trans x.property.2)
  first := fun p x y => Subtype.ext ((congrArg p.2.val.2 (h.first p.1 x.val y.val)).trans x.property.2)
  link := fun j l u p x y => Subtype.ext (congrArg p.2.val.2 (h.link j l u p.1 x.val y.val))
  last := fun p x y => Subtype.ext ((congrArg p.2.val.2 (h.last p.1 x.val y.val)).trans y.property.2)

def lists (T : Template) (k) (h : HMChain T.B) : HMChain (Select.target T k) where
  m := h.m
  pos := h.pos
  h := fun j p a b d => ⟨h.h j p.1 a.val b.val d.val,
    Select.Stable.tri p.2.property.2.1 _ (h.poly j) (h.idem j) a.property b.property d.property⟩
  poly := fun j p _ _ _ ha hb hd => ⟨trivial,h.poly j p.1 _ _ _ ha.2 hb.2 hd.2⟩
  idem := fun j p a => Subtype.ext (h.idem j p.1 a.val)
  first := fun p x y => Subtype.ext (h.first p.1 x.val y.val)
  link := fun j l u p x y => Subtype.ext (h.link j l u p.1 x.val y.val)
  last := fun p x y => Subtype.ext (h.last p.1 x.val y.val)
end HMChain

namespace Encoding
/-- The extension is shared by the two chains. The branch at index one
on mixed triples is the discriminator. -/
noncomputable def extend (j : Nat) (t : Tri B) : Tri (code B) := by
  classical
  exact fun _ x y z =>
    if h : y.1=x.1 ∧ z.1=x.1 then ⟨x.1,t x.1 x.2 (h.1 ▸ y.2) (h.2 ▸ z.2)⟩
    else if j=0 then x else if j=1 ∧ x ≠ y then x else z

theorem same (j) (t : Tri B) (i) (x y z : B.D i) :
    extend j t () ⟨i,x⟩ ⟨i,y⟩ ⟨i,z⟩ = ⟨i,t i x y z⟩ := by simp [extend]

theorem extend_pres (j) {t : Tri B} (hp : TP t) : TP (extend j t) := by
  intro r x y z hx hy hz
  cases r with
  | inl r =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    obtain ⟨d,hd,ed⟩ := hz
    refine ⟨_,hp r a b d ha hb hd,?_⟩
    intro k
    change extend j t () (x k) (y k) (z k) = _
    rw [ea,eb,ed,same]
  | inr i =>
    let o : Fin 1 := 0
    change (x o).1 = i at hx
    change (y o).1 = i at hy
    change (z o).1 = i at hz
    change (extend j t () (x o) (y o) (z o)).1=i
    unfold extend
    rw [dif_pos (And.intro (hy.trans hx.symm) (hz.trans hx.symm))]
    exact hx

noncomputable def kkCode (c : Chain B) : Chain (code B) where
  n := c.n
  len := c.len
  d := fun j => extend j (c.d j)
  poly := fun j => extend_pres j (c.poly j)
  idem := by
    rintro j ⟨⟩ ⟨i,x⟩; rw [same,c.idem j i]
  first := by
    rintro ⟨⟩ ⟨i,x⟩ ⟨l,y⟩ ⟨k,z⟩
    simp [extend,c.first]
  last := by
    rintro ⟨⟩ ⟨i,x⟩ ⟨l,y⟩ ⟨k,z⟩
    by_cases h : l=i ∧ k=i
    · obtain ⟨rfl,rfl⟩ := h; rw [same,c.last]
    · have l := c.len
      simp [extend,h,show c.n ≠ 0 by omega,show c.n ≠ 1 by omega]
  even := by
    rintro j lt ev ⟨⟩ ⟨i,x⟩ ⟨l,y⟩
    by_cases e : l=i
    · subst l; simp only [same,(c.even j lt ev i x y).1,(c.even j lt ev i x y).2,and_self]
    · have ne : j ≠ 1 := by omega
      by_cases a : j=0
      · subst j; simp [extend,e]
      · simp [extend,e,ne,a]
  odd := by
    rintro j lt od ⟨⟩ ⟨i,x⟩ ⟨l,y⟩
    by_cases e : l=i
    · subst l; rw [same,same,c.odd j lt od i]
    · simp [extend,e,show j ≠ 0 by omega]

noncomputable def hmCode (h : HMChain B) : HMChain (code B) where
  m := h.m
  pos := h.pos
  h := fun j => extend j (h.h j)
  poly := fun j => extend_pres j (h.poly j)
  idem := by rintro j ⟨⟩ ⟨i,x⟩; rw [same,h.idem j i]
  first := by
    rintro ⟨⟩ ⟨i,x⟩ ⟨l,y⟩
    by_cases e : l=i
    · subst l; rw [same,h.first]
    · simp [extend,e]; exact Eq.symm
  link := by
    rintro j pos lt ⟨⟩ ⟨i,x⟩ ⟨l,y⟩
    by_cases e : l=i
    · subst l; rw [same,same,h.link j pos lt i]
    · simp [extend,e,show j ≠ 0 by omega]
  last := by
    rintro ⟨⟩ ⟨i,x⟩ ⟨l,y⟩
    by_cases e : l=i
    · subst l; rw [same,h.last]
    · simp [extend,e,show h.m ≠ 0 from Nat.ne_of_gt h.pos]
end Encoding
end KK
