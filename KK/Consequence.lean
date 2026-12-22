module
public import KK.Product
public import KK.Induction
public import KK.Language
public import KK.SearchProof

@[expose] public section
namespace KK
variable {σ : Sig} {A B : Model σ}

theorem pathwidth_transfer (outward : Hom A B) (inward : Hom B A)
    (h : PathwidthDuality A) : PathwidthDuality B := by
  obtain ⟨k,d⟩ := h
  refine ⟨k,?_⟩
  intro I ei no
  obtain ⟨P,ep,w,f,bad⟩ := d I ei (fun ⟨a⟩ => no ⟨outward.comp a⟩)
  exact ⟨P,ep,w,f,fun ⟨b⟩ => bad ⟨inward.comp b⟩⟩

namespace Ordinary
theorem WeakChain.diag (c : WeakChain B) (j : Nat) (i) (x : B.D i) :
    c.d j i x x x = c.e i x := by
  have early (k) (le : k ≤ c.n) : c.d k i x x x = c.e i x := by
    induction k with
    | zero => exact c.first i x x x
    | succ k ih =>
      have eq : c.d k i x x x = c.d (k+1) i x x x := by
        by_cases even : k % 2 = 0
        · exact (c.even k le even i x x).1
        · exact c.odd k le (by omega) i x x
      exact eq.symm.trans (ih (by omega))
  by_cases le : j ≤ c.n
  · exact early j le
  · rw [c.pad j (by omega),c.last]

def WeakChain.power (c : WeakChain B) (n : Nat) : Hom B B where
  map := it c.e n
  pres := by
    intro r x h
    induction n with
    | zero => exact h
    | succ n ih =>
      have a := c.poly 0 r _ _ _ ih ih ih
      simp only [c.first] at a
      exact a

/-- Retract onto the fixed points of an idempotent power of the common
diagonal. This avoids any need to choose a core of the template. -/
theorem normalize (T : Template) (c : WeakChain T.B) :
    ∃ U : Model T.σ, (∀ i, Enumerated (U.D i)) ∧ (∀ i, Nonempty (U.D i)) ∧
    Nonempty (Hom U T.B) ∧ Nonempty (Hom T.B U) ∧ Nonempty (Chain U) := by
  obtain ⟨m,pos,idem⟩ := stable_power T.ss T.ds c.e
  cases m with
  | zero => omega
  | succ n =>
    let p := c.power (n+1)
    let D (i) := {x : T.B.D i // p.map i x = x}
    let U : Model T.σ := ⟨D,fun r x => T.B.rel r (fun j => (x j).val)⟩
    let out : Hom U T.B := ⟨fun _ x => x.val,fun _ _ h => h⟩
    let back : Hom T.B U := ⟨fun i x => ⟨p.map i x,idem i x⟩,fun r x h => p.pres r x h⟩
    let g := back.comp (c.power n)
    have undo (i) (x : U.D i) : g.map i (c.e i x.val) = x := by
      have eq : it c.e n i (c.e i x.val) = x.val := by
        rw [show c.e i x.val = it c.e 1 i x.val from rfl,← it_add]
        exact x.property
      change back.map i (it c.e n i (c.e i x.val)) = x
      rw [eq]
      exact Subtype.ext x.property
    let d : Nat → Tri U := fun j i x y z => g.map i (c.d j i x.val y.val z.val)
    refine ⟨U,fun i => enum_sub (T.ds i) _,fun i => ⟨back.map i (Classical.choice (T.live i))⟩,
      ⟨out⟩,⟨back⟩,⟨⟨c.n,c.len,d,?_,?_,?_,?_,?_,?_⟩⟩⟩
    · intro j r a b z ha hb hz
      exact g.pres r _ (c.poly j r _ _ _ (out.pres r a ha) (out.pres r b hb) (out.pres r z hz))
    · intro j i x
      unfold d
      rw [c.diag,undo]
    · intro i x y z
      unfold d
      rw [c.first,undo]
    · intro i x y z
      unfold d
      rw [c.last,undo]
    · intro j lt e i x y
      obtain ⟨a,b⟩ := c.even j lt e i x.val y.val
      exact ⟨congrArg (g.map i) a,congrArg (g.map i) b⟩
    · intro j lt e i x y
      exact congrArg (g.map i) (c.odd j lt e i x.val y.val)

theorem excluded_pathwidth (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : ObstructionInput) {L} (B : Structure L) (finite : Finite B) (live : Nonempty B.D) (ex : Excludes B) :
    PathwidthDuality B.model := by
  obtain ⟨c⟩ := alg B finite live ex
  let T := B.template finite live
  obtain ⟨U,d,live,⟨out⟩,⟨back⟩,⟨h⟩⟩ := normalize T c
  let W : Template := ⟨T.σ,U,T.sorts,T.cover,T.rels,d,live⟩
  exact pathwidth_transfer out back (chain_pathwidth bkw (product_blocker cube block) W h)
end Ordinary
end KK
