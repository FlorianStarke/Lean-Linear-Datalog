module
public import KK.HM
/-! Symmetric linear Datalog for all the decision queries of a selection tree. -/
@[expose] public section
namespace KK
open Ordinary

theorem coreHM_of_chain {L} {B : Structure L} (finite : Finite B) (h : HMChain B.model) :
    CoreHM B := by
  obtain ⟨C,hc⟩ := exists_core B finite
  obtain ⟨⟨u⟩,⟨v⟩⟩ := hc.2.2
  obtain ⟨g,undo,_⟩ := hc.2.1 (v.comp u)
  let r := g.comp v
  let f : Nat → Tri C.model := fun j i x y z =>
    r.map i (h.h j i (u.map i x) (u.map i y) (u.map i z))
  refine ⟨C,hc,h.m,f,h.pos,?_,?_,?_,?_⟩
  · intro j _ _ a x y z hx hy hz
    exact r.pres a _ (h.poly j a _ _ _ (u.pres a x hx) (u.pres a y hy) (u.pres a z hz))
  · intro x y; unfold f; rw [h.first]; exact undo x
  · intro j l t x y; unfold f; rw [h.link j l t]
  · intro x y; unfold f; rw [h.last]; exact undo y

namespace Select
def flatLang (σ : Sig) : Lang := ⟨(Encoding.sig σ).R,(Encoding.sig σ).ar⟩

def flat {σ} (B : Model σ) : Structure (flatLang σ) := ⟨Var B,(Encoding.code B).rel⟩

theorem flat_hom {σ} (I B : Model σ) :
    Nonempty (Hom (flat I).model (flat B).model) ↔ Nonempty (Hom I B) := by
  constructor
  · exact fun ⟨w⟩ => ⟨Encoding.forgetHom w⟩
  · rintro ⟨w⟩
    let f : Var I → Var B := fun x => ⟨x.1,w.map _ x.2⟩
    refine ⟨⟨fun _ => f,?_⟩⟩
    intro r a ha
    cases r with
    | inr i => exact ha
    | inl r =>
      obtain ⟨x,hx,eq⟩ := ha
      refine ⟨_,w.pres r x hx,?_⟩
      intro j; change f (a j) = _; rw [eq]

/-- If there are no sorts only the nullary facts need checking. -/
def SymTests (T : Template) := Nonempty T.σ.S → SymDatalog (flat (named T.B))

theorem sym_tests (bkw : OneSortedNU) (block : BlockerInput) (dal : DalmauInput)
    (refs : SymInputs) (T : Template) (c : Chain T.B) (h : HMChain T.B) : SymTests T := by
  intro live
  let E := expanded T
  let U := Encoding.template E live
  let D := flat (named T.B)
  have f : Finite D := ⟨U.ds (),U.rels⟩
  have n : Nonempty D.D := U.live ()
  have pw := chain_pathwidth bkw block U (Encoding.kkCode (expandChain c))
  exact (refs.kazda D f n).mpr ⟨dal D f n pw, coreHM_of_chain f (Encoding.hmCode h.named)⟩

/-- Inspect every decision site, including the intermediate pinned
replacement instance before the lists are formed. -/
def Plan.allSymmetric {T} (p : Plan T) : Prop := by
  induction p with
  | @leaf U _ _ => exact SymTests U
  | @step U _ _ _ _ q _ hd _ _ _ _ _ _ _ _ _ _ _ _ left right =>
    exact SymTests U ∧ SymTests (U.lift q hd) ∧ left ∧ right

theorem all_sites (bkw : OneSortedNU) (block : BlockerInput) (dal : DalmauInput)
    (refs : SymInputs) {T} (p : Plan T) (c : Chain T.B) (h : HMChain T.B) :
    p.allSymmetric := by
  induction p with
  | @leaf U _ _ => exact sym_tests bkw block dal refs U c h
  | @step U _ k _ _ q hp hd hr s _ _ _ _ _ _ _ _ _ _ left right =>
    let L := U.lift q hd
    let lc : Chain L.B := liftChain c hp hr
    let lh : HMChain L.B := h.lift hp hr
    exact ⟨sym_tests bkw block dal refs U c h,sym_tests bkw block dal refs L lc lh,
      left (inherited L k lc) (HMChain.lists L k lh),right (U.subChain s c) (HMChain.restricted U s h)⟩

theorem symmetric_selection (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (dal : DalmauInput) (refs : SymInputs) {L} (B : Structure L)
    (live : Nonempty B.D) (both : BothChains B) :
    ∃ (C : Structure L) (hc : CoreOf C B) (inh : Nonempty C.D)
      (u : Hom C.model B.model) (p : Plan (C.template hc.1 inh)),
      p.allSymmetric ∧ CorrectGraph B.model (coreQuery u p) := by
  obtain ⟨C,hc,⟨c⟩,hm⟩ := both
  obtain ⟨h⟩ := hm_typed hm
  obtain ⟨⟨u⟩,⟨v⟩⟩ := hc.2.2
  have inh : Nonempty C.D := live.elim (fun x => ⟨v.map () x⟩)
  obtain ⟨p,good⟩ := selection bkw cube block (C.template hc.1 inh) c
  exact ⟨C,hc,inh,u,p,all_sites bkw (product_blocker cube block) dal refs p c h,
    compose_query u v p good⟩
end Select
end KK
