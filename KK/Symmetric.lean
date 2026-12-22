module
public import KK.SymSpec
public import KK.Core
@[expose] public section
namespace KK.Ordinary
def Atom.map {L} (f : X → Y) : Atom L X → Atom L Y
  | .rel r a => .rel r (f ∘ a)
  | .eq x y => .eq (f x) (f y)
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

/-- Keep the dimension of the pp-power. Reuse its pins and take the
minor H(x,x,y) of its clause. This avoids a transitivity assumption. -/
theorem order_of_horn {L} {B : Structure L} (h : Constructs B horn) : Constructs B stCon := by
  obtain ⟨n,pos,S,pp,⟨v⟩,⟨u⟩⟩ := h
  let idx (j : Fin 3) : Fin 2 := if j=2 then 1 else 0
  let R : ∀ r, (Fin (orderLang.ar r) → (Fin n → B.D)) → Prop
    | .pin b, a => S (.singleton b) a
    | .le, a => S .clause (fun j => a (idx j))
  refine ⟨n,pos,R,?_,⟨⟨v.map,?_⟩⟩,⟨⟨u.map,?_⟩⟩⟩
  · intro r
    cases r with
    | pin b => exact pp (.singleton b)
    | le => exact pp_pull (pp .clause) (fun p => (idx p.1,p.2))
  · intro r a ha
    cases r with
    | pin b => exact v.pres (.singleton b) a ha
    | le =>
      have test := v.pres .clause (fun j => a (idx j)) ha
      exact fun h => test h h
  · intro r a ha
    cases r with
    | pin b => exact u.pres (.singleton b) a ha
    | le => exact u.pres .clause (fun j => a (idx j)) (fun h _ => ha h)

theorem sym_of_main {L} (B : Structure L) (f : Finite B) (live : Nonempty B.D)
    (main : Classification B) (refs : SymInputs) : SymClassification B := by
  have hm := refs.starke B f live
  have kk := main.core_path.trans main.path_linear
  have both : BothChains B ↔ CoreChain B ∧ CoreHM B := by
    constructor
    · rintro ⟨C,c,k,m⟩; exact ⟨⟨C,c,k⟩,⟨C,c,m⟩⟩
    · rintro ⟨k,C,c,m⟩; exact ⟨C,c,on_every_core c k,m⟩
  refine ⟨(refs.kazda B f live).trans ((and_congr kk.symm Iff.rfl).trans both.symm),?_,?_⟩
  · rw [both,kk,main.linear_exclusions,hm]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun p => h.1 (order_of_horn p),h.2⟩,h.1⟩⟩
  · rw [refs.width B f live,hm]
    exact and_comm
end KK.Ordinary
