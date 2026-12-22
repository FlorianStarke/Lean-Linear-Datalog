module
public import KK.Rank
public import KK.Lift
public import KK.Encoding
@[expose] public section
namespace KK
open Template

noncomputable def phase (k : Nat) (T : Template) : Nat := by
  classical exact if Ready T k then 0 else 1

def Bad (k : Nat) (T : Template) := (∀ i, T.size i ≤ k) ∧ Nonempty (Chain T.B) ∧ ¬ Bounded T.B

theorem upper (T : Template) : ∃ k, ∀ i, T.size i ≤ k := by
  refine ⟨(T.sorts.map T.size).sum,?_⟩
  have aux (l : List T.σ.S) (i) (hi : i ∈ l) : T.size i ≤ (l.map T.size).sum := by
    induction l with
    | nil => cases hi
    | cons j l ih =>
      rcases List.mem_cons.mp hi with rfl | m
      · simp
      · have := ih m; simp; omega
  exact fun i => aux _ _ (T.cover _)

/-- The induction on the maximum domain size, the existence of a pointed
operation, and the descending vector of counts. -/
theorem bounded_of_chain (base : NUBase) (block : BlockerInput)
    (T₀ : Template) (c₀ : Chain T₀.B) : Bounded T₀.B := by
  classical
  apply Classical.byContradiction; intro bad
  obtain ⟨k₀,ub₀⟩ := upper T₀
  obtain ⟨k,⟨U,hU⟩,small⟩ := minimum id (fun n => ∃ T, Bad n T)
    (x:=k₀) ⟨T₀,ub₀,⟨c₀⟩,bad⟩
  obtain ⟨V,hV,low⟩ := minimum (phase k) (Bad k) hU
  let P (W : Template) := Bad k W ∧ phase k W = phase k V
  obtain ⟨T,⟨⟨ub,⟨c⟩,no⟩,eq⟩,minT⟩ := least_counts k P (T:=V) ⟨hV,rfl⟩
  have b : Blocker T.B := Classical.choice (block T ⟨c⟩ (fun nu => no (base T nu)))
  have smaller (s) : Bounded (T.reduced s) := by
    apply Classical.byContradiction; intro ns
    let W := T.subtemplate s
    have bw : Bad k W := ⟨fun p => Nat.le_trans (T.sub_size s p) (ub p.1),⟨T.subChain s c⟩,ns⟩
    have le : phase k W ≤ phase k T := by
      by_cases h : Ready T k
      · have child : Ready W k := T.sub_ready s ub h
        simp [phase,h,child]
      · simp [phase,h]; split <;> decide
    have ew := Nat.le_antisymm (Nat.le_trans le (Nat.le_of_eq eq)) (low W bw)
    exact minT W ⟨bw,ew⟩ (T.drop_sub s ub)
  have impossible (q : Bin T.B) (hp : BP q) (hd : Diag q) (hr : Retr q) (mv : Moves q)
      (lift : Bounded (liftTarget q)) : False := by
    obtain ⟨s,x,y,ar,top⟩ := T.pick_largest mv hr ub
    obtain ⟨j,hj⟩ := lift
    obtain ⟨t,ht⟩ := smaller s
    exact no ⟨_,T.transfer hp hd ar top hj ht⟩
  by_cases r : Ready T k
  · obtain ⟨q,hp,hd,hr,mv,miss⟩ := ready_rows T b ub r
    apply impossible q hp hd hr mv
    apply Classical.byContradiction; intro nh
    let W := T.lift q hd
    have bound (p : W.σ.S) : W.size p ≤ k-1 := by
      have le : W.size p ≤ T.size p.1 := T.lift_size q hd p
      have cap := ub p.1
      by_cases e : T.size p.1 = k
      · have strict : W.size p < T.size p.1 := card_proper (T.ds p.1)
          (Row q p.1 p.2) (miss p.1 e p.2)
        omega
      · omega
    obtain ⟨i,x,y,h,_⟩ := mv
    have two : 2 ≤ k := Nat.le_trans (at_least_two (T.ds i) h) (ub i)
    have contra : k ≤ k-1 := small (k-1) ⟨W,bound,⟨liftChain c hp hr⟩,nh⟩
    omega
  · obtain ⟨q,hp,sl,mv,least⟩ := minimal_sl T b c
    apply impossible q hp sl.1 sl.2.1 mv
    apply Classical.byContradiction; intro nh
    let W := T.lift q sl.1
    have bw : Bad k W := ⟨fun p => Nat.le_trans (T.lift_size q sl.1 p) (ub p.1),
      ⟨liftChain c hp sl.2.1⟩,nh⟩
    have wr : Ready W k := T.lift_ready k c hp sl mv least
    have le : phase k T ≤ phase k W := eq.symm ▸ low W bw
    simp [phase,r,wr] at le

/-- Theorem th:typed on nonempty sorts, from the NU and blocker inputs. -/
theorem chain_pathwidth (bkw : OneSortedNU) (block : BlockerInput)
    (T : Template) (c : Chain T.B) : PathwidthDuality T.B := by
  obtain ⟨k,h⟩ := bounded_of_chain (typed_base bkw) block T c
  exact ⟨k,tapes_to_obstruction T.live h⟩
end KK
