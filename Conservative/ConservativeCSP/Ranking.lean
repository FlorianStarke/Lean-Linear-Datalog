import ConservativeCSP.Inheritance
namespace ConservativeCSP

theorem enum_pi (n) (D : Fin n → Type) (e : ∀ i, Enumerated (D i)) : Enumerated (∀ i, D i) := by
  induction n with
  | zero => exact ⟨[fun i => Fin.elim0 i],fun f => by simp; funext i; exact Fin.elim0 i⟩
  | succ n ih =>
    let F (p : D 0 × (∀ i : Fin n, D i.succ)) : (∀ i, D i) := Fin.cases p.1 p.2
    apply enum_image (enum_prod (e 0) (ih (fun i => D i.succ) (fun i => e i.succ))) F
    intro f; exact ⟨(f 0,fun j => f j.succ),by funext j; exact Fin.cases rfl (fun _ => rfl) j⟩

structure Template where
  σ : Sig
  B : Model σ
  sorts : List σ.S
  cover : Covers sorts
  rels : Enumerated σ.R
  ds : ∀ i, Enumerated (B.D i)
  live : ∀ i, Nonempty (B.D i)

namespace Template
abbrev ss (T : Template) : Enumerated T.σ.S := ⟨T.sorts,T.cover⟩
noncomputable def size (T : Template) (i) := (listing (T.ds i)).length
noncomputable def mass (T : Template) (k) := (T.sorts.map (fun i => (2^k+1)^(T.size i))).sum
noncomputable def phase (T : Template) (k : Nat) : Nat := by classical exact if Ready T.B T.ds k then 0 else 1

noncomputable def listsAt (T : Template) (s i) := listing (enum_index T.ds s i)

noncomputable def subtemplate (T : Template) (s : T.σ.S) : Template where
  σ := listSig T.σ (ProperIndex T.B s)
  B := minus T.B s
  sorts := T.sorts.flatMap (fun i => (T.listsAt s i).map (Sigma.mk i))
  cover := by rintro ⟨i,p⟩; exact List.mem_flatMap.mpr ⟨i,T.cover _,List.mem_map.mpr ⟨p,covers _ p,rfl⟩⟩
  rels := enum_sigma T.rels (fun r => enum_pi _ _ (fun j => enum_index T.ds s (T.σ.ty r j)))
  ds := minusD T.ds s
  live := by
    rintro ⟨i,p⟩; by_cases eq : i=s
    · obtain ⟨x,h⟩ := (p.property.1 eq).1; exact ⟨x,h⟩
    · obtain ⟨x⟩ := T.live i; exact ⟨x,p.property.2 eq x⟩

theorem lift_symbols (T : Template) : Enumerated (LiftSym T.B) := by
  let tags := enum_sigma T.rels (fun r => enum_sub (enum_pi _ _ (fun j => T.ds (T.σ.ty r j))) (T.B.rel r))
  let units := enum_sigma T.ss (fun i => enum_prod (T.ds i) (enum_preds (T.ds i)))
  refine ⟨(listing tags).map (fun p => LiftSym.tag p.1 p.2.val p.2.property) ++
    (listing units).map (fun p => LiftSym.unary p.1 p.2.1 p.2.2),?_⟩
  intro r; cases r with
  | tag r c h => exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r,c,h⟩,covers tags _,rfl⟩)
  | unary i c L => exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,c,L⟩,covers units _,rfl⟩)

noncomputable def lift (T : Template) (q : Bin T.B) (qc : BC q) : Template where
  σ := liftSig T.B
  B := liftTarget q
  sorts := listing (enum_sigma T.ss T.ds)
  cover := covers _
  rels := T.lift_symbols
  ds := liftD T.ds q
  live := fun p => ⟨rowBase q qc p.1 p.2⟩

theorem sub_size (T : Template) (s) (p) : (T.subtemplate s).size p ≤ T.size p.1 :=
  card_sub _ _
theorem lift_size (T : Template) (q : Bin T.B) (qc : BC q) (p) :
    (T.lift q qc).size p ≤ T.size p.1 := card_sub _ _

theorem mass_step (T : Template) (s) {k} (ub : ∀ i, T.size i ≤ k) :
    (T.subtemplate s).mass k < T.mass k := by
  classical
  let M := 2^k+1
  let F (i) (p : ProperIndex T.B s i) := M^((T.subtemplate s).size ⟨i,p⟩)
  let W (i) := ((T.listsAt s i).map (F i)).sum
  have P {X : Type} (l : List X) : (powerLists l).length = 2^l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [powerLists,ih,Nat.pow_succ]; omega
  have listBound (i) : (T.listsAt s i).length ≤ 2^(T.size i) := by
    have low := card_sub (enum_preds (T.ds i)) (fun L => (i=s → (∃ x,L x) ∧ (∃ x,¬L x)) ∧ (i≠s → ∀x,L x))
    apply Nat.le_trans low
    let l := listing (T.ds i)
    have h := shortest (enum_preds (T.ds i)) ((powerLists l).map (fun xs a => a ∈ xs)) (by
      intro p; refine List.mem_map.mpr ⟨_,filter_mem_power l (fun x => decide (p x)),?_⟩
      funext x; apply propext; simp [l,covers (T.ds i) x])
    simpa [size,l,P] using h
  have sumBound {X : Type} (l : List X) (f : X → Nat) (v) (hf : ∀ x, f x ≤ v) :
      (l.map f).sum ≤ l.length*v := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (hf x) ih
  have mono {a b : Nat} (h : a ≤ b) : M^a ≤ M^b := Nat.pow_le_pow_right (Nat.succ_pos _) h
  have same (i) (ne : i≠s) : W i ≤ M^(T.size i) := by
    let full : ProperIndex T.B s i := ⟨fun _ => True,fun e => (ne e).elim,fun _ _ => trivial⟩
    have h := shortest (enum_index T.ds s i) [full] (by
      intro p; simp; apply Subtype.ext; funext x; apply propext
      exact ⟨fun _ => trivial,fun _ => p.property.2 ne x⟩)
    have l1 : (T.listsAt s i).length ≤ 1 := h
    apply Nat.le_trans (sumBound (T.listsAt s i) (F i) (M^T.size i) (fun p => mono (T.sub_size s ⟨i,p⟩)))
    simpa using Nat.mul_le_mul_right (M^T.size i) l1
  have strict : W s < M^(T.size s) := by
    obtain ⟨x⟩ := T.live s
    have pos : 0 < T.size s := List.length_pos_of_mem (covers (T.ds s) x)
    obtain ⟨n,en⟩ : ∃ n, T.size s = n+1 := ⟨T.size s-1,by omega⟩
    have sm (p : ProperIndex T.B s s) : (T.subtemplate s).size ⟨s,p⟩ ≤ n := by
      have hh : (T.subtemplate s).size ⟨s,p⟩ < T.size s := card_proper (T.ds s) p.val (p.property.1 rfl).2
      omega
    have h := sumBound (T.listsAt s s) (F s) (M^n) (fun p => mono (sm p))
    have cap := Nat.le_trans (listBound s) (Nat.pow_le_pow_right (by decide : 0<2) (ub s))
    apply Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.mul_le_mul_right _ cap))
    rw [en,Nat.pow_succ,Nat.mul_comm (M^n)]
    change 2^k*M^n < (2^k+1)*M^n
    rw [Nat.add_mul,Nat.one_mul]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.succ_pos _))
  have le (i) : W i ≤ M^(T.size i) := by by_cases e : i=s; exact e ▸ Nat.le_of_lt strict; exact same i e
  have sumLe (l : List T.σ.S) : (l.map W).sum ≤ (l.map (fun i => M^T.size i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => exact Nat.add_le_add (le i) ih
  have sumLt (l : List T.σ.S) (hs : s∈l) : (l.map W).sum < (l.map (fun i => M^T.size i)).sum := by
    induction l with
    | nil => cases hs
    | cons i l ih =>
      rcases List.mem_cons.mp hs with eq | mem
      · subst i; exact Nat.add_lt_add_of_lt_of_le strict (sumLe l)
      · exact Nat.add_lt_add_of_le_of_lt (le i) (ih mem)
  have flat (l : List T.σ.S) :
      ((l.flatMap (fun i => (T.listsAt s i).map (Sigma.mk i))).map
        (fun p => M^((T.subtemplate s).size p))).sum = (l.map W).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append_nat,ih,List.map_cons,List.sum_cons,List.map_map]; rfl
  change _ < (T.sorts.map (fun i => M^T.size i)).sum
  have hs := sumLt T.sorts (T.cover s)
  rw [← flat T.sorts] at hs
  exact hs
end Template
end ConservativeCSP
