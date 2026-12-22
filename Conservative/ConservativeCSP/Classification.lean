import ConservativeCSP.Chains
import ConservativeCSP.PairCondition
namespace ConservativeCSP.Ordinary

/-- Directions of the published theorems used below. BKL is
Bulatov--Krokhin--Larose, Theorem 17 in LNCS 5250 (Theorem 16 in the author version). -/
structure Literature : Prop where
  bkw : OneSortedNU
  post : Post
  dalmau : ∀ {L} (B : Structure L), Finite B → (PathwidthDuality B.model ↔ LinearDatalog B)
  bkl : ∀ {L} (B : Structure L), Finite B → IsCore B → PathwidthDuality B.model → KK B

/-- Each field identifies its condition with the pair condition (a). -/
structure Classification {L} (B : Structure L) : Prop where
  pathwidth : PairProperty B.model ↔ PathwidthDuality B.model
  datalog : PairProperty B.model ↔ LinearDatalog B
  kearnesKiss : PairProperty B.model ↔ KK B
  pp : PairProperty B.model ↔ NoConstruction B
  localPP : PairProperty B.model ↔ NoLocal B

/-- Strengthening for signatures naming every unary set of size at most three. -/
theorem six_conditions_small_unaries (references : Literature) {L} (B : Structure L) (finite : Finite B)
    (small : SmallUnary B) : Classification B := by
  have core := small_core small
  have toPath : PairCondition B.model → PathwidthDuality B.model :=
    conservative_pathwidth references.bkw (B.template finite)
  have toKK := references.bkl B finite core
  have toPP : KK B → NoConstruction B := kk_no_construction
  have toPair := local_to_pair references.post finite_preservation finite small
  have backPP : NoConstruction B → PairCondition B.model := fun h => toPair (no_construction_local h)
  have backKK : KK B → PairCondition B.model := fun h => backPP (toPP h)
  have path : PairCondition B.model ↔ PathwidthDuality B.model := ⟨toPath,fun h => backKK (toKK h)⟩
  have forward : PairCondition B.model → NoConstruction B := fun h => toPP (toKK (toPath h))
  have raw := pair_property_iff (small_ternary_conservative small)
  exact ⟨raw.trans path,(raw.trans path).trans (references.dalmau B finite),
    raw.trans ⟨fun h => toKK (toPath h),backKK⟩,raw.trans ⟨forward,backPP⟩,
    raw.trans ⟨fun h => no_construction_local (forward h),toPair⟩⟩
/-- The conservative classification (th:conservative). -/
theorem six_conditions (references : Literature) {L} (B : Structure L) (finite : Finite B)
    (conservative : Conservative B) : Classification B :=
  six_conditions_small_unaries references B finite (fun xs _ => conservative (fun x => x∈xs))
end ConservativeCSP.Ordinary
