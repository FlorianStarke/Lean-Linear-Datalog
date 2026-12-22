import ConservativeCSP.Ranking
/-! The many-sorted induction. The published near-unanimity theorem enters as an
explicit argument to the main theorem. No induction or transfer principle is assumed. -/
namespace ConservativeCSP
open Template

def NUBase := ∀ T : Template, allNU T.B → Bounded T.B
abbrev Rank := Nat × Nat × Nat
abbrev Below := Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)
noncomputable def rank (T : Template) (k : Nat) : Rank := (k,T.phase k,T.mass k)

theorem at_least_two {X : Type} (e : Enumerated X) {a b : X} (ne : a≠b) :
    2 ≤ (listing e).length := by
  classical
  have ha := covers e a
  have hb := covers e b
  cases h : listing e with
  | nil => simp [h] at ha
  | cons c l =>
    cases l with
    | nil => simp [h] at ha hb; exact (ne (ha.trans hb.symm)).elim
    | cons d l => simp

theorem another {X : Type} (e : Enumerated X) (c : X) (large : 2 ≤ (listing e).length) :
    ∃ d, d≠c := by
  classical
  apply Classical.byContradiction; intro no
  have one := shortest e [c] (by intro x; simp; exact Classical.byContradiction (fun h => no ⟨x,h⟩))
  simp at one; omega

private theorem induction_step (base : NUBase) (T : Template) (k : Nat)
    (ih : ∀ U j, Below (rank U j) (rank T k) → (∀ i, U.size i ≤ j) → PairCondition U.B → Bounded U.B)
    (ub : ∀ i, T.size i ≤ k) (pairs : PairCondition T.B) : Bounded T.B := by
  classical
  by_cases loc : localNU T.B
  · exact base T (globalNU T.ss T.ds loc)
  obtain ⟨a,x,y,ne,bad⟩ : ∃ (a : T.σ.S) (x y : T.B.D a), x ≠ y ∧ ¬∃ f : Operation T.B, NU f.op a x y := by
    apply Classical.byContradiction; intro no; apply loc
    intro i u v uv; exact Classical.byContradiction (fun h => no ⟨i,u,v,uv,h⟩)
  have k2 : 2 ≤ k := Nat.le_trans (at_least_two (T.ds a) ne) (ub a)
  have sub (s : T.σ.S) : Bounded (minus T.B s) := by
    let U := T.subtemplate s
    have le : U.phase k ≤ T.phase k := by
      by_cases h : Ready T.B T.ds k
      · have child : Ready U.B U.ds k := minus_ready T.ds ub s h
        simp [Template.phase,h,child]
      · simp [Template.phase,h]; split <;> decide
    have low : Below (rank U k) (rank T k) := by
      apply Prod.Lex.right
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact Prod.Lex.left _ _ lt
      · change Prod.Lex Nat.lt Nat.lt (U.phase k,U.mass k) (T.phase k,T.mass k)
        rw [eq]; exact Prod.Lex.right _ (T.mass_step s ub)
    exact ih U k low (fun p => Nat.le_trans (T.sub_size s p) (ub p.1)) (minus_pairs s pairs)
  have back (q : Bin T.B) (qp : BP q) (qc : BC q) (mv : Moves q) (hl : Bounded (liftTarget q)) :
      Bounded T.B := by
    obtain ⟨s,c,d,ar⟩ := mv
    obtain ⟨j,hj⟩ := hl
    obtain ⟨w,hw⟩ := sub s
    exact ⟨_,transfer qp qc ar T.ds hj hw⟩
  by_cases ready : Ready T.B T.ds k
  · obtain ⟨f,point⟩ := ready
    obtain ⟨p,hp⟩ := failing_minor f ne (fun h => bad ⟨f,h⟩)
    let q := binaryMinor f p
    have qc := binaryMinor_cons f p
    have qp := binaryMinor_pres f p
    have mv : Moves q := hp.elim (fun h => ⟨a,x,y,h⟩) (fun h => ⟨a,y,x,h⟩)
    apply back q qp qc mv
    let U := T.lift q qc
    apply ih U (k-1) (show Below (rank U (k-1)) (rank T k) from Prod.Lex.left _ _ (show k-1 < k by omega)) _ (lift_pairs q pairs)
    intro z
    have sz := T.lift_size q qc z
    have os := ub z.1
    by_cases e : T.size z.1 = k
    · obtain ⟨c,hc⟩ := point z.1 e
      have ⟨sing,avoid⟩ := shrink_rows qc c (fun d => hc d p)
      have omits : ∃ v, ¬ Row q z.1 z.2 v := by
        by_cases ce : z.2 = c
        · obtain ⟨v,nv⟩ := another (T.ds z.1) c (show 2 ≤ T.size z.1 by omega)
          exact ⟨v,fun h => nv ((sing v).1 (ce ▸ h))⟩
        · exact ⟨c,avoid z.2 ce⟩
      have strict : U.size z < T.size z.1 := card_proper (T.ds z.1) _ omits
      omega
    · change (T.lift q qc).size z ≤ k-1; omega
  · obtain ⟨r,rp,rc,rm,ra⟩ := asymmetric_candidate pairs ne bad
    obtain ⟨q,qp,qc,qm,subr,minimal⟩ := minimal_below T.ss T.ds rp rc rm
    have asym : Asym q := fun i b d h g => ra i b d (subr i b d h) (subr i d b g)
    obtain ⟨t,tp,tc,ht⟩ := choose_ternary pairs qc qp qm minimal
    obtain ⟨f,hf⟩ := pointed_operation qc qp asym tp tc ht T.ds k ub
    let U := T.lift q qc
    have can : Ready U.B U.ds k := ⟨f,fun z _ => ⟨_,hf z⟩⟩
    have low : Below (rank U k) (rank T k) := by
      apply Prod.Lex.right; apply Prod.Lex.left
      simp [Template.phase,can,ready]
    exact back q qp qc qm (ih U k low (fun z => Nat.le_trans (T.lift_size q qc z) (ub z.1)) (lift_pairs q pairs))

/-- Theorem th:typedpair, the pair condition implies bounded path tests for every finite many-sorted template. -/
theorem pair_to_bounded (base : NUBase) (T : Template) (pairs : PairCondition T.B) : Bounded T.B := by
  have recur (v : Rank) : ∀ U j, rank U j = v → (∀ i, U.size i ≤ j) → PairCondition U.B → Bounded U.B := by
    induction v using (show WellFounded Below from WellFoundedRelation.wf).induction with
    | h v smaller =>
      intro U j e ub h
      exact induction_step base U j (fun V n lt => smaller (rank V n) (e ▸ lt) V n rfl) ub h
  let k := (T.sorts.map T.size).sum
  have maxBound (l : List T.σ.S) (i) (hi : i∈l) : T.size i ≤ (l.map T.size).sum := by
    induction l with
    | nil => cases hi
    | cons u l ih =>
      rcases List.mem_cons.mp hi with rfl | m
      · simp
      · have := ih m; simp; omega
  exact recur _ T k rfl (fun i => maxBound _ _ (T.cover i)) pairs
end ConservativeCSP
