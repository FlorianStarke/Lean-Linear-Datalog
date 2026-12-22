module
public import KK.SymSearch
public import KK.Readout
public import KK.Symmetric
public import KK.Empty
public import KK.Padding
public import KK.Exclusions
public import KK.Complement

/-! The public statements in the independent challenge. -/
@[expose] public section
namespace KK

/-- The many-sorted result, including arbitrary finite relations. -/
theorem kearnesKiss (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) : PathwidthDuality T.B := by
  exact chain_pathwidth bkw (product_blocker cube block) T c

/-- The searches for negative and positive instances, given bounded pathwidth
duality. This implication has no literature hypotheses. -/
theorem pathwidthSearch (T : Template) (pw : PathwidthDuality T.B) :
    Search.Clocked T.B ∧ Search.Positive T.B := by
  have eb := enum_sigma T.ss T.ds
  have d := Search.of_pathwidth T.live pw
  exact ⟨Search.clocked eb d,Search.positive eb d⟩

/-- The finite-domain result with the two explicit families of forbidden
pp-constructions. The search for positive instances uses inductive counting. -/
theorem finiteCSP (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) {L : Ordinary.Lang} (B : Ordinary.Structure L)
    (finite : Ordinary.Finite B) (ex : Ordinary.Excludes B) :
    PathwidthDuality B.model ∧ Search.Clocked B.model ∧ Search.Positive B.model := by
  by_cases live : Nonempty B.D
  · have pw := Ordinary.excluded_pathwidth bkw cube block alg B finite live ex
    exact ⟨pw,pathwidthSearch (B.template finite live) pw⟩
  · have empty : ∀ i, ¬ Nonempty (B.model.D i) := fun _ => live
    have eb : Enumerated (Var B.model) :=
      enum_sigma ⟨[()],by intro i; cases i; simp⟩ (fun _ => finite.1)
    have d := empty_search empty
    exact ⟨empty_pathwidth empty,Search.clocked eb d,Search.positive eb d⟩

/-- A linear Datalog program derives its goal exactly on unsatisfiable inputs. -/
theorem linearDatalog (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (dalmau : Ordinary.DalmauInput)
    {L : Ordinary.Lang} (B : Ordinary.Structure L) (finite : Ordinary.Finite B)
    (ex : Ordinary.Excludes B) : Ordinary.LinearDatalog B := by
  by_cases live : Nonempty B.D
  · exact dalmau B finite live (finiteCSP bkw cube block alg B finite ex).1
  · exact Ordinary.empty_datalog B finite live

/-- th:typed including mixed empty and nonempty sorts and nullary symbols. -/
theorem typed (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    {σ : Sig} (B : Model σ) (ss : Enumerated σ.S) (rs : Enumerated σ.R)
    (ds : ∀ i, Enumerated (B.D i)) (c : Chain B) : PathwidthDuality B := by
  let T : Template := ⟨σ,Padding.padded B,listing ss,covers ss,rs,
    fun i => Padding.finite (ds i),fun _ => Padding.inhabited _⟩
  exact Padding.remove_padding (kearnesKiss bkw cube block T (Padding.fillChain c))

/-- lem:kk-boolean. This implication uses no literature assumptions. -/
theorem excludes_of_chain {L} (B : Ordinary.Structure L) (c : Chain B.model) :
    Ordinary.Excludes B := by
  let e : Hom B.model B.model := ⟨fun _ x => x,fun _ _ h => h⟩
  exact Ordinary.weak_excludes (Ordinary.pull c e e)

/-- The new implication (i) to (ii) in th:main, isolated from necessity,
the algebraic obstruction theorem and Dalmau's correspondence. -/
theorem core_pathwidth (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    {L} (B : Ordinary.Structure L) (h : Ordinary.CoreChain B) : PathwidthDuality B.model := by
  obtain ⟨C,⟨fin,_,⟨u⟩,⟨v⟩⟩,⟨c⟩⟩ := h
  exact pathwidth_transfer u v (typed bkw cube block C.model
    ⟨[()],by intro i; cases i; simp⟩ fin.2 (fun _ => fin.1) c)

/-- th:main. All earlier results used as inputs are arguments. -/
theorem classification (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (bkl : Ordinary.NecessityInput)
    (dalmau : Ordinary.DalmauEquivalence) {L} (B : Ordinary.Structure L)
    (finite : Ordinary.Finite B) (live : Nonempty B.D) : Ordinary.Classification B := by
  have toCore (h : PathwidthDuality B.model) : Ordinary.CoreChain B := by
    obtain ⟨C,hC⟩ := Ordinary.exists_core B finite
    obtain ⟨⟨u⟩,⟨v⟩⟩ := hC.2.2
    exact ⟨C,hC,bkl C hC.1 (live.elim fun x => ⟨v.map () x⟩) hC.2.1 (pathwidth_transfer v u h)⟩
  have d := dalmau B finite live
  exact ⟨⟨core_pathwidth bkw cube block B,toCore⟩,d,
    ⟨fun l => Ordinary.core_excludes (toCore (d.mpr l)),
     fun ex => d.mp (Ordinary.excluded_pathwidth bkw cube block alg B finite live ex)⟩⟩

/-- cor:symmetric with both chains on the same core. -/
theorem symmetric (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (alg : Ordinary.ObstructionInput) (bkl : Ordinary.NecessityInput)
    (dalmau : Ordinary.DalmauEquivalence) (refs : Ordinary.SymInputs)
    {L} (B : Ordinary.Structure L) (finite : Ordinary.Finite B) (live : Nonempty B.D) :
    Ordinary.SymClassification B :=
  Ordinary.sym_of_main B finite live (classification bkw cube block alg bkl dalmau B finite live) refs

/-- prop:transfer stated with the activity hypothesis and the paper's width convention. -/
theorem width_bound (T : Template) {q : Bin T.B} (hp : BP q) (hd : Diag q) (hr : Retr q)
    {s : T.σ.S} (active : Active q s) (top : T.TopActive q s) {j t}
    (liftDual : ObstructionDual (liftTarget q) (j+1))
    (subDual : ObstructionDual (T.reduced s) (t+1)) :
    ObstructionDual T.B (t+j+1+1) := by
  obtain ⟨_,_,ar⟩ := (active_iff_arrow hr s).mp active
  exact T.transfer_width hp hd ar top liftDual subDual

/-- lem:nu-search. A move and an absorbing binary polymorphism on the
replacement template exist even in the near-unanimity base case. -/
theorem absorbing_tags (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) (big : ∃ i, 2 ≤ T.size i) :
    ∃ (q : Bin T.B) (d : Diag q), BP q ∧ Retr q ∧ Moves q ∧
      Absorbs (liftTarget q) (tagVal d) :=
  search_arrow (product_blocker cube block) T c big

/-- The finite recursion underlying th:search. Its interpretation and
coordinate readout are in KK.Plan and KK.Readout. -/
theorem selection_plan (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (T : Template) (c : Chain T.B) : Nonempty (Select.Plan T) :=
  Select.plan_exists bkw (product_blocker cube block) T c

/-- Last paragraph of the search appendix. All singleton decision tests
in the fixed tree have symmetric linear Datalog programs after encoding. -/
theorem symmetric_plan (bkw : OneSortedNU) (cube : CubeNUInput) (block : CubeBlockerInput)
    (dal : Ordinary.DalmauInput) (refs : Ordinary.SymInputs) (T : Template)
    (c : Chain T.B) (h : HMChain T.B) : ∃ p : Select.Plan T, p.allSymmetric := by
  obtain ⟨p⟩ := selection_plan bkw cube block T c
  exact ⟨p,Select.all_sites bkw (product_blocker cube block) dal refs p c h⟩

end KK
