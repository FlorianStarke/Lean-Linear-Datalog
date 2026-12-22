import ConservativeCSP.Preservation
namespace ConservativeCSP.Ordinary

theorem pp_preserves_ternary {L} {B : Structure L} {t : Tri B.model} (tp : TP t)
    {X : Type} {R : (X → B.D) → Prop} (pp : PPDef B R) {a b c} (ha : R a) (hb : R b) (hc : R c) :
    R (fun j => t () (a j) (b j) (c j)) := by
  obtain ⟨m,atoms,formula⟩ := pp
  obtain ⟨u,hu⟩ := (formula a).1 ha
  obtain ⟨v,hv⟩ := (formula b).1 hb
  obtain ⟨w,hw⟩ := (formula c).1 hc
  let A := Sum.elim a u
  let B' := Sum.elim b v
  let C := Sum.elim c w
  apply (formula _).2
  refine ⟨fun j => t () (u j) (v j) (w j),?_⟩
  have eq : Sum.elim (fun j => t () (a j) (b j) (c j)) (fun j => t () (u j) (v j) (w j)) =
      (fun j => t () (A j) (B' j) (C j)) := by funext j; cases j <;> rfl
  rw [eq]; intro atom mem
  cases atom with
  | rel r xs => exact tp r _ _ _ (hu _ mem) (hv _ mem) (hw _ mem)
  | eq x y =>
    change t () (A x) (B' x) (C x) = t () (A y) (B' y) (C y)
    rw [show A x=A y from hu _ mem,show B' x=B' y from hv _ mem,show C x=C y from hw _ mem]

/-- Transport the chain through the pp-power. Rigidity of endomorphisms of the
target gives the two endpoint projection identities after transport. -/
theorem chains_under_power {L G} {B : Structure L} {C : Structure G} (h : KK B) (p : Constructs B C)
    (fixed : ∀ w : Hom C.model C.model, ∀ x, w.map () x=x) : KK C := by
  obtain ⟨n,d,n2,poly,first,last,steps⟩ := h
  obtain ⟨m,_,S,pp,⟨back⟩,⟨emb⟩⟩ := p
  let P : Structure G := ⟨Fin m → B.D,S⟩
  let point (j : Nat) (x y z : P.D) : P.D := fun k => d j () (x k) (y k) (z k)
  have pres (j) (hj : j≤n) : TP (B:=P.model) (fun _ => point j) := by
    intro r a b c ha hb hc
    exact pp_preserves_ternary (poly j hj) (pp r)
      (a:=fun p => a p.1 p.2) (b:=fun p => b p.1 p.2) (c:=fun p => c p.1 p.2) ha hb hc
  let q (j : Nat) : Tri C.model := fun _ x y z => back.map () (point j (emb.map () x) (emb.map () y) (emb.map () z))
  have liftEq (x y z : C.D) (j l) (e : ∀ k, d j () (emb.map () x k) (emb.map () y k) (emb.map () z k)
      = d l () (emb.map () x k) (emb.map () y k) (emb.map () z k)) : q j () x y z=q l () x y z :=
    congrArg (back.map ()) (funext e)
  refine ⟨n,q,n2,?_,?_,?_,?_⟩
  · intro j hj r a b c ha hb hc
    exact back.pres r _ (pres j hj r _ _ _ (emb.pres r a ha) (emb.pres r b hb) (emb.pres r c hc))
  · intro x y z
    exact (congrArg (back.map ()) (funext (fun k => first (emb.map () x k) (emb.map () y k) (emb.map () z k)))).trans
      (fixed (back.comp emb) x)
  · intro x y z
    exact (congrArg (back.map ()) (funext (fun k => last (emb.map () x k) (emb.map () y k) (emb.map () z k)))).trans
      (fixed (back.comp emb) z)
  · intro j hj x y
    have H (k) := steps j hj (emb.map () x k) (emb.map () y k)
    exact ⟨fun even => ⟨liftEq _ _ _ _ _ (fun k => ((H k).1 even).1),
      liftEq _ _ _ _ _ (fun k => ((H k).1 even).2)⟩,fun odd => liftEq _ _ _ _ _ (fun k => (H k).2 odd)⟩

private theorem fixed_horn (w : Hom horn.model horn.model) (x) : w.map () x=x :=
  w.pres (.singleton x) (fun _ => x) rfl

private theorem fixed_affine (w : Hom affine.model affine.model) (x) : w.map () x=x :=
  w.pres (.pin x) (fun _ => x) rfl

/-- Odd links preserve the value on (0,0,1) by an identity of the chain.
For an even link, it suffices to recover that value from the even identities. -/
private theorem no_chain {L} (R : ∀ r : L.R, (Fin (L.ar r) → Bool) → Prop)
    (recover : ∀ t u : Tri (Structure.model (⟨Bool,R⟩ : Structure L)), TP t → TP u →
      (∀ x y, t () x y y = u () x y y ∧ t () x y x = u () x y x) →
      t () false false true = u () false false true) : ¬ KK (⟨Bool,R⟩ : Structure L) := by
  rintro ⟨n,d,_,hp,first,last,steps⟩
  have constant (j) (le : j≤n) : d j () false false true = false := by
    induction j with
    | zero => exact first _ _ _
    | succ j ih =>
      have lt : j<n := by omega
      have link : d j () false false true=d (j+1) () false false true := by
        by_cases even : j%2=0
        · exact recover _ _ (hp _ (by omega)) (hp _ le) (fun x y => (steps j lt x y).1 even)
        · exact (steps j lt false true).2 (by omega)
      exact link.symm.trans (ih (by omega))
  exact Bool.noConfusion ((constant n (Nat.le_refl n)).symm.trans (last false false true))

theorem horn_no_chain : ¬ KK horn := by
  apply no_chain (L:=hornLang) horn.rel
  intro t u ht hu links
  have test (v : Tri horn.model) (vp : TP v) (a b c : Fin 3 → Bool) (x : horn.rel .clause a)
      (y : horn.rel .clause b) (z : horn.rel .clause c) :
      v () (a 0) (b 0) (c 0)=true → v () (a 1) (b 1) (c 1)=true → v () (a 2) (b 2) (c 2)=true :=
    vp .clause a b c x y z
  have key (v : Tri horn.model) (vp : TP v) : v () false false true = true ↔
      v () false true true = true ∧ v () true false true = true := by
    have all₀ : horn.rel .clause (triple false false false) := by dsimp [horn]; decide
    have all₁ : horn.rel .clause (triple true true true) := by dsimp [horn]; decide
    have up : horn.rel .clause (triple false false true) := by dsimp [horn]; decide
    exact ⟨fun h => ⟨test v vp _ _ _ all₀ up all₁ h h,test v vp _ _ _ up all₀ all₁ h h⟩,
      fun ⟨h,g⟩ => test v vp (triple false true false) (triple true false false) _ (by dsimp [horn]; decide) (by dsimp [horn]; decide) all₁ h g⟩
  have ht' := key t ht
  have hu' := key u hu
  rw [(links false true).1,(links true false).2] at ht'
  exact Bool.eq_iff_iff.mpr (ht'.trans hu'.symm)

theorem affine_no_chain : ¬ KK affine := by
  apply no_chain (L:=affineLang) affine.rel
  intro t u ht hu links
  have key (v : Tri affine.model) (vp : TP v) :
      (v () false true true ^^ v () false true false ^^ v () false false true)=false :=
    vp .zeroSum (triple false false false) (triple true true false) (triple true false true) rfl rfl rfl
  have h := key t ht
  have g := key u hu
  rw [(links false true).1,(links false true).2] at h
  have cancel (a b x y : Bool) (h : (a ^^ b ^^ x)=false) (g : (a ^^ b ^^ y)=false) : x=y := by
    cases a <;> cases b <;> cases x <;> cases y <;> first | rfl | contradiction
  exact cancel _ _ _ _ h g

theorem kk_no_construction {L} {B : Structure L} (h : KK B) : NoConstruction B :=
  ⟨fun p => horn_no_chain (chains_under_power h p fixed_horn),
   fun p => affine_no_chain (chains_under_power h p fixed_affine)⟩
end ConservativeCSP.Ordinary
