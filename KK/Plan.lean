module
public import KK.PinQueries
public import KK.Padding
/-! A finite tree of reductions for ordered solution selection.
No constructor permits an arbitrary choice of a solution. -/
@[expose] public section
namespace KK.Select
open Template

/-- At each internal node the first subtree selects solutions on the
strictly smaller tag lists, and the second on the restricted template.
The decision bounds and the exponent are independent of the instance. -/
inductive Plan : Template → Type 1 where
  | leaf {T : Template} (decisions : Decisions T.B) (small : ∀ i, T.size i < 2) : Plan T
  | step {T : Template} (decisions : Decisions T.B)
      (k : Nat) (big : 2 ≤ k) (ub : ∀ i, T.size i ≤ k)
      (q : Bin T.B) (hp : BP q) (hd : Diag q) (hr : Retr q)
      (s : T.σ.S) (c d : T.B.D s) (ar : Arrow q s c d) (top : T.TopActive q s)
      (n : Nat) (unif : Uniform T n) (liftDecisions : Decisions (liftTarget q))
      (meet : Absorbs (liftTarget q) (tagVal hd))
      (tags : Plan (child (T.lift q hd) k)) (rest : Plan (T.subtemplate s)) : Plan T

noncomputable def singleton (T : Template) (small : ∀ i, T.size i < 2) : Selector T.B := by
  intro I _ _ yes
  let a := fun i => Classical.choice (T.live i)
  refine ⟨fun i _ => a i,?_⟩
  obtain ⟨w⟩ := yes
  intro r x hx
  apply Eq.mp _ (w.pres r x hx)
  apply congrArg (T.B.rel r); funext j
  exact Classical.byContradiction fun ne => Nat.not_le_of_lt (small _) (at_least_two (T.ds _) ne)

/-- Only structural recursion on a fixed plan. The selector for a pinned
instance is called once per successful test in the ordered composition. -/
noncomputable def Plan.run {T} (p : Plan T) : Selector T.B := by
  induction p with
  | @leaf U _ small => exact singleton U small
  | @step U _ k big _ q hp hd _ s c d ar top n unif _ meet _ _ tags rest =>
    exact byReplacement hp hd ar top unif (byTags (U.lift q hd) big meet tags) rest

noncomputable def Plan.depth {T} (p : Plan T) : Nat := by
  induction p with
  | leaf => exact 0
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b => exact max a b + 1

/-- Well-foundedness uses the maximum size, followed by descending counts.
There is no phase flag and no near-unanimity stopping case. -/
theorem plan_exists (bkw : OneSortedNU) (block : BlockerInput) (T₀ : Template) (c₀ : Chain T₀.B) :
    Nonempty (Plan T₀) := by
  classical
  apply Classical.byContradiction; intro no
  let failure (k : Nat) (T : Template) :=
    (∀ i, T.size i ≤ k) ∧ Nonempty (Chain T.B) ∧ ¬ Nonempty (Plan T)
  obtain ⟨k₀,ub₀⟩ := upper T₀
  obtain ⟨k,⟨U,hu⟩,low⟩ := minimum id (fun k => ∃ T, failure k T) (x:=k₀)
    ⟨T₀,ub₀,⟨c₀⟩,no⟩
  obtain ⟨T,⟨ub,⟨c⟩,bad⟩,least⟩ := least_counts k (failure k) hu
  have dec := decisions bkw block T c
  by_cases large : ∃ i, 2 ≤ T.size i
  · obtain ⟨q,hd,hp,hr,mv,meet⟩ := search_arrow block T c large
    obtain ⟨s,a,b,ar,top⟩ := T.pick_largest mv hr ub
    obtain ⟨n,unif⟩ := uniform_power T
    have big := Nat.le_trans (at_least_two (T.ds s) ar.1) (ub s)
    let L := T.lift q hd
    let lc : Chain L.B := liftChain c hp hr
    have upperL (p) : L.size p ≤ k := Nat.le_trans (T.lift_size q hd p) (ub p.1)
    have tags : Nonempty (Plan (child L k)) := by
      apply Classical.byContradiction; intro h
      have strict (p) : (child L k).size p ≤ k-1 := Nat.le_sub_one_of_lt (smaller L upperL p)
      have le : k ≤ k-1 := low (k-1) ⟨child L k,strict,⟨inherited L k lc⟩,h⟩
      omega
    have rest : Nonempty (Plan (T.subtemplate s)) := by
      apply Classical.byContradiction; intro h
      exact least _ ⟨fun p => Nat.le_trans (T.sub_size s p) (ub p.1),
        ⟨T.subChain s c⟩,h⟩ (T.drop_sub s ub)
    exact bad ⟨.step dec k big ub q hp hd hr s a b ar top n unif (decisions bkw block L lc)
      meet (Classical.choice tags) (Classical.choice rest)⟩
  · exact bad ⟨.leaf dec (fun i => Nat.lt_of_not_ge (fun h => large ⟨i,h⟩))⟩

def Query {T} (p : Plan T) (I : Model T.σ) (vs : List (Var I)) (cv : Covers vs)
    (i) (x : I.D i) (b : T.B.D i) :=
  ∃ h : Nonempty (Hom I T.B), (p.run I vs cv h).map i x = b

theorem coherent {T} (p : Plan T) (I : Model T.σ) (vs : List (Var I)) (cv : Covers vs) :
    (Nonempty (Hom I T.B) → ∃ w : Hom I T.B, ∀ i x b, Query p I vs cv i x b ↔ w.map i x = b) ∧
    (¬ Nonempty (Hom I T.B) → ∀ i x b, ¬ Query p I vs cv i x b) := by
  constructor
  · intro yes; exact ⟨p.run I vs cv yes,fun _ _ _ => ⟨fun ⟨_,e⟩ => e,fun e => ⟨yes,e⟩⟩⟩
  · exact fun no _ _ _ ⟨yes,_⟩ => no yes

end KK.Select
