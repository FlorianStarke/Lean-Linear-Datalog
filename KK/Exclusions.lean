module
public import KK.Core
/-! Preservation and the two obstruction calculations. The Horn
calculation is adapted from the earlier conservative development. -/
@[expose] public section
namespace KK.Ordinary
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


/-- Lift a weak chain to a pp-power and then compose with the two
homomorphisms. The common diagonal is an endomorphism of the target. -/
theorem through_power {L G} {B : Structure L} {C : Structure G} (c : WeakChain B.model)
    (p : Constructs B C) (fixed : ∀ w : Hom C.model C.model, ∀ x, w.map () x=x) :
    Nonempty (Chain C.model) := by
  obtain ⟨m,_,S,pp,⟨back⟩,⟨emb⟩⟩ := p
  let P : Structure G := ⟨Fin m → B.D,S⟩
  let point (j : Nat) (x y z : P.D) : P.D := fun k => c.d j () (x k) (y k) (z k)
  have pres (j) : TP (B:=P.model) (fun _ => point j) := by
    intro r a b z ha hb hz
    exact pp_preserves_ternary (c.poly j) (pp r)
      (a:=fun p => a p.1 p.2) (b:=fun p => b p.1 p.2) (c:=fun p => z p.1 p.2) ha hb hz
  let q (j : Nat) : Tri C.model := fun _ x y z =>
    back.map () (point j (emb.map () x) (emb.map () y) (emb.map () z))
  have poly (j) : TP (q j) := fun r a b z ha hb hz =>
    back.pres r _ (pres j r _ _ _ (emb.pres r a ha) (emb.pres r b hb) (emb.pres r z hz))
  have diag (j) (x : C.D) : q j () x x x = x :=
    fixed ⟨fun i a => q j i a a a,fun r t h => poly j r t t t h h h⟩ x
  refine ⟨⟨c.n,c.len,q,poly,fun j _ => diag j,?_,?_,?_,?_⟩⟩
  · intro i x y z
    apply Eq.trans _ (diag 0 x)
    apply congrArg (back.map ())
    funext k
    simp only [point,c.first]
  · intro i x y z
    apply Eq.trans _ (diag c.n z)
    apply congrArg (back.map ())
    funext k
    simp only [point,c.last]
  · intro j lt ev i x y
    have link (k) := c.even j lt ev () (emb.map () x k) (emb.map () y k)
    exact ⟨congrArg (back.map ()) (funext fun k => (link k).1),
      congrArg (back.map ()) (funext fun k => (link k).2)⟩
  · intro j lt od i x y
    exact congrArg (back.map ()) (funext fun k =>
      c.odd j lt od () (emb.map () x k) (emb.map () y k))

def triple (a b c : X) (j : Fin 3) : X := if j = 0 then a else if j = 1 then b else c

theorem no_chain {L} (C : Structure L) (a b : C.D) (ne : a ≠ b)
    (recover : ∀ t u : Tri C.model, TP t → TP u →
      (∀ x y, t () x y y = u () x y y ∧ t () x y x = u () x y x) →
      t () a a b = u () a a b) : ¬ Nonempty (Chain C.model) := by
  rintro ⟨c⟩
  have constant (j) (le : j ≤ c.n) : c.d j () a a b = a := by
    induction j with
    | zero => exact c.first _ _ _ _
    | succ j ih =>
      have link : c.d j () a a b = c.d (j+1) () a a b := by
        by_cases even : j%2=0
        · exact recover _ _ (c.poly _) (c.poly _) (c.even j le even ())
        · exact c.odd j le (by omega) () a b
      exact link.symm.trans (ih (by omega))
  exact ne ((constant c.n (Nat.le_refl _)).symm.trans (c.last () a a b))

theorem horn_no_chain : ¬ Nonempty (Chain horn.model) := by
  apply no_chain horn false true Bool.false_ne_true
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

/-- For a fixed sum of two entries there is at most one possible third entry. -/
theorem unique_third {p : Nat} (a : Nat) (x y : Fin p)
    (hx : (a+x.val)%p=0) (hy : (a+y.val)%p=0) : x=y := by
  obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero hx
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hy
  apply Fin.ext
  by_cases lt : i < j
  · have h := Nat.mul_le_mul_left p lt
    rw [Nat.mul_succ] at h
    omega
  by_cases gt : j < i
  · have h := Nat.mul_le_mul_left p gt
    rw [Nat.mul_succ] at h
    omega
  have : i = j := by omega
  subst j; omega

/-- Primality is unnecessary. Use rows (0,0,0), (-1,1,0), (-1,0,1).
The first two columns are even-link patterns. -/
theorem lin_no_chain (p : Nat) (hp : 2 ≤ p) : ¬ Nonempty (Chain (lin p).model) := by
  let z : Fin p := ⟨0,by omega⟩
  let o : Fin p := ⟨1,by omega⟩
  let m : Fin p := ⟨p-1,by omega⟩
  apply no_chain (lin p) z o (fun e => Nat.zero_ne_one (congrArg Fin.val e))
  intro t u ht hu links
  have key (v : Tri (lin p).model) (hv : TP v) :
      ((v () z m m).val + (v () z o z).val + (v () z z o).val)%p = 0 := by
    have zero : (lin p).rel .zeroSum (triple z z z) := Nat.zero_mod _
    have h : p-1+1 = p := by omega
    have a : (lin p).rel .zeroSum (triple m o z) := by
      change (p-1+1+0)%p=0
      rw [h,Nat.mod_self]
    have b : (lin p).rel .zeroSum (triple m z o) := by
      change (p-1+0+1)%p=0
      rw [Nat.add_zero,h,Nat.mod_self]
    exact hv .zeroSum _ _ _ zero a b
  have h := key t ht
  rw [(links z m).1,(links z o).2] at h
  exact unique_third _ _ _ h (key u hu)

theorem weak_excludes {L} {B : Structure L} (c : WeakChain B.model) : Excludes B := by
  constructor
  · intro h
    exact horn_no_chain (through_power c h (fun w x => w.pres (.singleton x) (fun _ => x) rfl))
  · intro p prime h
    exact lin_no_chain p prime.1 (through_power c h (fun w x => w.pres (.pin x) (fun _ => x) rfl))

theorem core_excludes {L} {B : Structure L} (h : CoreChain B) : Excludes B := by
  obtain ⟨C,⟨_,_,⟨u⟩,⟨v⟩⟩,⟨c⟩⟩ := h
  exact weak_excludes (pull c u v)
end KK.Ordinary
