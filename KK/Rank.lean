module
public import KK.Retraction
@[expose] public section
namespace KK.Template

/-- Count domains of size at least n, with multiplicity in the covering list. -/
noncomputable def count (T : Template) (n : Nat) :=
  (T.sorts.filter fun i => decide (n ≤ T.size i)).length

theorem filtered_one {X : Type} (e : Enumerated X) (p : X → Bool)
    (uniq : ∀ a b, p a → p b → a=b) : ((listing e).filter p).length ≤ 1 := by
  classical
  by_cases ex : ∃ a, p a
  · obtain ⟨a,ha⟩ := ex
    have le := shortest e (a::(listing e).filter (fun x => !(p x))) (by
      intro b
      by_cases h : p b
      · exact List.mem_cons.mpr (.inl (uniq _ _ h ha))
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨covers e _,by simp [h]⟩)))
    have eq (l : List X) : (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => cases h : p x <;> simp [h] <;> omega
    rw [List.length_cons] at le
    have := eq (listing e); omega
  · suffices ((listing e).filter p) = [] by simp [this]
    exact List.eq_nil_iff_forall_not_mem.mpr fun x h => ex ⟨x,(List.mem_filter.mp h).2⟩

theorem counts (T : Template) (s) (n) (hn : T.size s ≤ n) :
    (T.subtemplate s).count n ≤ T.count n ∧
    (n = T.size s → (T.subtemplate s).count n < T.count n) := by
  classical
  let U := T.subtemplate s
  let splitAt (i) := (T.children s i).map (Sigma.mk i)
  let new (l : List T.σ.S) := ((l.flatMap splitAt).filter (fun p => decide (n ≤ U.size p))).length
  let old (l : List T.σ.S) := (l.filter (fun i => decide (n ≤ T.size i))).length
  let test (i) (p : T.Idx s i) := decide (n ≤ U.size ⟨i,p⟩)
  let weight (i) := ((T.children s i).filter (test i)).length
  have one (i) : weight i ≤ 1 := by
    apply filtered_one (T.enum_idx s i) (test i)
    have full (p : T.Idx s i) (h : test i p) : p.val = whole := by
      by_cases lt : T.size s < T.size i
      · exact p.property.2.2.2.2.2.2 lt
      · have ge : n ≤ (T.subtemplate s).size ⟨i,p⟩ := of_decide_eq_true h
        exact (T.unchanged s i p (by omega)).1
    exact fun a b ha hb => Subtype.ext ((full a ha).trans (full b hb).symm)
  have none (i) (low : T.size i < n ∨ i=s) : weight i = 0 := by
    suffices ((T.children s i).filter (test i)) = [] by simp [weight,this]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have ge : n ≤ (T.subtemplate s).size ⟨i,p⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
    have le : (T.subtemplate s).size ⟨i,p⟩ ≤ T.size i := T.sub_size s _
    rcases low with low | rfl
    · omega
    · exact (T.unchanged _ _ p (by omega)).2 rfl
  have step (i l) : new (i::l) = weight i + new l := by
    have aux (a : List (T.Idx s i)) :
        ((a.map (Sigma.mk i)).filter (fun p => decide (n ≤ U.size p))).length =
        (a.filter (test i)).length := by
      induction a with
      | nil => rfl
      | cons p l ih =>
        by_cases e : n ≤ U.size ⟨i,p⟩
        · have h : test i p = true := decide_eq_true e
          simp only [List.map_cons,List.filter_cons,h,decide_eq_true e,if_true,List.length_cons,ih]
        · have h : test i p = false := decide_eq_false e
          simp only [List.map_cons,List.filter_cons,h,decide_eq_false e,Bool.false_eq_true,if_false,ih]
    unfold new
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    exact congrArg (· + _) (aux (T.children s i))
  have bound (l : List T.σ.S) : new l ≤ old l ∧
      (s ∈ l → n = T.size s → new l < old l) := by
    induction l with
    | nil => exact ⟨Nat.le_refl _,by simp⟩
    | cons i l ih =>
      rw [step]
      have eq : old (i::l) = (if n ≤ T.size i then 1 else 0) + old l := by
        by_cases e : n ≤ T.size i <;> simp [old,e,Nat.add_comm]
      rw [eq]
      have le : weight i ≤ (if n ≤ T.size i then 1 else 0) := by
        split
        · exact one i
        · rw [none i (.inl (by omega))]; exact Nat.le_refl _
      refine ⟨Nat.add_le_add le ih.1,?_⟩
      intro mem en
      rcases List.mem_cons.mp mem with rfl | m
      · rw [none _ (.inr rfl),if_pos (Nat.le_of_eq en)]; omega
      · exact Nat.add_lt_add_of_le_of_lt le (ih.2 m en)
  exact ⟨(bound T.sorts).1,(bound T.sorts).2 (T.cover s)⟩

def Drop (k : Nat) (U T : Template) := ∃ m, m ≤ k ∧ U.count m < T.count m ∧
  ∀ n, m < n → n ≤ k → U.count n ≤ T.count n

theorem drop_sub (T : Template) (s) {k} (ub : ∀ i, T.size i ≤ k) :
    Drop k (T.subtemplate s) T :=
  ⟨T.size s,ub s,(T.counts s _ (Nat.le_refl _)).2 rfl,fun n h _ => (T.counts s n (by omega)).1⟩

/-- Finite lexicographic minimisation, with no bound on the number of copies
of domains smaller than the selected sort. -/
theorem least_counts (k : Nat) (P : Template → Prop) {T} (h : P T) :
    ∃ V, P V ∧ ∀ U, P U → ¬ Drop k U V := by
  induction k generalizing P T with
  | zero =>
    obtain ⟨V,hv,minV⟩ := minimum (fun t => count t 0) P h
    refine ⟨V,hv,?_⟩
    rintro U hu ⟨m,le,lt,_⟩
    have := minV U hu; rw [show m=0 by omega] at lt; omega
  | succ k ih =>
    obtain ⟨V,hv,minV⟩ := minimum (fun t => count t (k+1)) P h
    let Q (W : Template) := P W ∧ W.count (k+1) = V.count (k+1)
    obtain ⟨W,⟨hw,eq⟩,minW⟩ := ih Q (T:=V) ⟨hv,rfl⟩
    refine ⟨W,hw,?_⟩
    rintro U hu ⟨m,le,lt,above⟩
    have base := minV U hu
    by_cases e : m=k+1
    · rw [e] at lt; omega
    · have := above (k+1) (by omega) (by omega)
      exact minW U ⟨hu,by omega⟩ ⟨m,by omega,lt,fun n a b => above n a (by omega)⟩

theorem pick_largest (T : Template) {q : Bin T.B} (mv : Moves q) (r : Retr q) {k}
    (ub : ∀ i, T.size i ≤ k) :
    ∃ s x y, Arrow q s x y ∧ T.TopActive q s := by
  classical
  obtain ⟨a,x,y,h⟩ := mv
  obtain ⟨s,⟨b,d,ar⟩,least⟩ := minimum (fun i => k - T.size i) (fun i => ∃ u v, Arrow q i u v)
    (x:=a) ⟨x,y,h⟩
  refine ⟨s,b,d,ar,?_⟩
  intro i big u v
  apply Eq.symm; apply Classical.byContradiction; intro ne
  have := least i ⟨u,_,ne,r i u v⟩
  have := ub i; omega
end KK.Template
