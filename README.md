# Finite-domain constraint satisfaction in linear Datalog

Lean 4 formalisation accompanying the paper *Finite-domain constraint satisfaction in linear Datalog* by Manuel Bodirsky and Florian Starke. The proofs are aligned with the TeX source `linear-datalog-6.tex` of the arXiv version, which has 3,661 lines. Its SHA-256 digest is recorded in [formalization.yaml](formalization.yaml). No manuscript file is required to build the proofs.

Start with [Solution.lean](Solution.lean) for the general results and [Classification.lean](Conservative/ConservativeCSP/Classification.lean) for the direct conservative proof. The two Lake projects are self-contained and use separate namespaces. Both use only Lean 4.24.0-rc1 and its standard library.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), which fetches the pinned toolchain from [lean-toolchain](lean-toolchain). No other dependencies are needed. From the directory containing this file, run

```sh
sh check.sh
```

The script builds the general solution, builds the standalone [challenge](Challenge.lean), replays the general proof twice, then builds and replays the conservative proof. The log of a clean build is in [verification.txt](verification.txt). The workflow in [.github/workflows/check.yml](.github/workflows/check.yml) runs the same script on every push.

The 13 deliberate `sorry` warnings arise only from the comparison statements in the challenge. Neither solution imports that file. [Audit.lean](Audit.lean) checks [comparator.json](comparator.json), replays the solution in a fresh Std environment, then replaces the overlapping interface declarations with those of the standalone challenge and checks the proof terms against its exact theorem types. In each replay it checks the 13 comparison statements and 22 supporting theorems for transitive axiom dependencies. [Conservative/Replay.lean](Conservative/Replay.lean) performs a separate replay and checks 14 theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The literature assumptions below occur in theorem types. These local checks use Lean’s kernel. The official Comparator and a second independent kernel have not been run.

## Main results

Line numbers refer to the TeX source of the arXiv version. Names in the first table have prefix `KK.`.

| Manuscript label and line | Lean declaration | What is proved |
| --- | --- | --- |
| `th:main` 134 | `classification` | A chain on the core, bounded pathwidth duality, linear Datalog and the two pp-exclusions are equivalent for a finite nonempty template. |
| `main:kk` to `main:pw` 137–138 | `core_pathwidth` | The sufficiency implication uses only the one-sorted NU and two algebraic inputs. |
| `cor:symmetric` 351 | `symmetric` | All four conditions, with both chains on the same core and explicit rule-reversal semantics. |
| `lem:kk-boolean` 544 | `excludes_of_chain` | Direct pp-preservation and obstruction proof without literature assumptions. |
| `th:typed` 761 | `typed` | Includes empty sorts, no sorts and nullary symbols. `kearnesKiss` is the nonempty-sorts version. |
| `def:active` 1276, `prop:transfer` 1622 | `active_iff_arrow`, `width_bound` | The chosen sort has maximum size among active sorts. Child widths j and t give parent width t+j+1. |
| `lem:choice` 2369 | `ready_rows`, `partial_exists`, `minimal_sl` | Selection of a shrinking operation or a minimal partial semilattice. |
| `lem:monoid` 2548 | `two_idempotents_general` | The two minimality classes share a single argument. |
| `lem:binary` 2615, `lem:swap` 2703 | `normalize_meet`, `balanced`, `cancel_case` | A binary operation absorbs the tag in both positions. |
| `lem:tag` 2747, `lem:point` 2762 | `meet_exists`, `restore_meet`, `majority_through`, `Template.lift_ready` | The ternary majority constructed from meet and join works through every tag. |
| `lem:nu-search` 3474 | `absorbing_tags` | The absorbing operation also exists in the NU case. |
| `th:search` 3441 | `selection_plan`, `Select.selection`, `Select.padded_selection`, `Select.ordinary_selection` | A fixed finite reduction tree selects one homomorphism per satisfiable ordered instance. The query graph is empty on unsatisfiable inputs. |
| Deterministic search, 3641–3659 | `symmetric_plan`, `Select.symmetric_selection` | Every decision site in the selection tree for a core with both chains admits symmetric linear Datalog after encoding. |

The earlier entry points `finiteCSP`, `linearDatalog` and `pathwidthSearch` are retained. The first two allow an empty ordinary target. The last proves the two decision searches from pathwidth duality alone.

### How the proofs fit together

[Core.lean](KK/Core.lean) constructs a core by minimising the domain size among finite homomorphically equivalent templates. A positive idempotent power of an endomorphism fixes the whole core. The theorem `on_every_core` transports a chain to any chosen core. [Exclusions.lean](KK/Exclusions.lean) transports a weak chain through a pp-power and uses pins to recover the projections. For the affine obstruction the rows (0,0,0), (−1,1,0) and (−1,0,1) force agreement on (0,0,1) at every even link. This calculation works for every modulus at least two.

The central induction is in [Induction.lean](KK/Induction.lean). [Smaller.lean](KK/Smaller.lean) requires A to be the whole domain away from the selected sort. It represents p(A) by fixed points of p in A. Incompatible symbols have empty interpretations. [Retraction.lean](KK/Retraction.lean) and [Guard.lean](KK/Guard.lean) hold the root in the outer bag while attaching a test. Lean counts bag capacity, so `t+j+1+1` denotes width t+j+1. [Rank.lean](KK/Rank.lean) uses descending cumulative counts with multiplicity in a covering list. The reduction still forces a strict drop.

[Point.lean](KK/Point.lean) removes the two nonunit maps by successive iteration. A positive stabilising exponent suffices. [Lift.lean](KK/Lift.lean) constructs the ternary majority of the draft, replacing the older higher-arity construction. [Tag.lean](KK/Tag.lean) handles the NU case by choosing a shortest list of coordinates whose minor reflects the tag.

### Ordered solution selection

[Plan.lean](KK/Plan.lean) specifies a tree with two constructors. A leaf has only singleton domains. Each step stores its arrow, the absorbing property, the decision guarantees, a uniform exponent and two strictly smaller subproblems. The tree depends on the template alone. The evaluator recurses on that tree. Its input includes a covering list of the variables, so any enumeration in the prescribed order may be used.

* [TagLists.lean](KK/TagLists.lean) proves simultaneous feasibility of all attainable tags. It uses the values attainable after imposing these tags. Those sets are closed under every idempotent polymorphism.
* [Ordered.lean](KK/Ordered.lean) orders the lifted variables lexicographically, composes the pinned replacements in input order and passes to the restricted instance. A common positive exponent for all endomaps of the fixed sorts plays the role of k factorial.
* [PinQueries.lean](KK/PinQueries.lean) expresses the feasibility tests in a fixed singleton expansion, including the two nested tests for a list entry. [Readout.lean](KK/Readout.lean) gives a single-value fold for each coordinate of the composite, linear bounds on child enumeration lengths, and the correctness of simultaneous answers. It transfers selection through padding and through a core.
* [HM.lean](KK/HM.lean) and [SymSearch.lean](KK/SymSearch.lean) propagate both chains through the two children, pins and the one-sorted encoding. The mixed-sort extension uses the discriminator at index one. `Select.flat_hom` verifies the encoding of input homomorphisms.

The decision proofs give a polynomially clocked reachability search and positive certificates by inductive counting. The selection proofs formalise the reductions, list tests, ordered scans, recursion and answer consistency. The final conversion of implicit input queries into machines using logarithmic work space remains external. The selectors are noncomputable Lean definitions. No bit-level space bound, hardness reduction, class separation or executable solver is claimed.

## Direct conservative proof

The nested project uses prefix `ConservativeCSP.`. Its proof of the pair implication is independent of the general induction.

| Manuscript label and line | Lean declaration |
| --- | --- |
| `th:conservative` 274 | `Ordinary.six_conditions` in [Classification.lean](Conservative/ConservativeCSP/Classification.lean), with fields in manuscript order |
| `prop:transfer` 1622 | `obstruction_transfer` for any active sort with an arrow |
| `lem:bool` 1880 | `Ordinary.failed_pair` in [Boolean.lean](Conservative/ConservativeCSP/Boolean.lean), using only singleton names and the failed pair |
| `lem:local-nu` 1915 and `lem:conspoint` 2072 | `globalNU` and `pointed_operation` |
| `th:typedpair` 2132 | `typed_pair_theorem` in [PairCondition.lean](Conservative/ConservativeCSP/PairCondition.lean) |
| `sec:digraph` 3081 | `FourVertex.program_correct` in [WalkProgram.lean](Conservative/ConservativeCSP/WalkProgram.lean) |
| `sec:phases` 3240 | [Phases.lean](Conservative/ConservativeCSP/Phases.lean) checks the finite operation tables, preservation, leaf codomains and all five sort profiles. The arbitrary-arity non-NU argument for this example is outside these finite checks. |

The affine template now has both Boolean pins and the zero-sum relation. The proof of finite preservation used in the failed-pair argument is internal. The earlier strengthening `six_conditions_small_unaries` is retained.

## Mathematical inputs

Inputs are propositions passed as arguments. The labels below refer to the manuscript’s bibliography.

| Argument | Scope |
| --- | --- |
| `OneSortedNU` | Barto, Kozik and Willard, Theorem 7. A one-sorted finite template with NU has bounded pathwidth duality. |
| `CubeNUInput` | The combined cube-term and Kearnes–Kiss consequence in `lem:cubenu`, for finite idempotent clones. |
| `CubeBlockerInput` | The projectivity conclusion of Marković, Maróti and McKenzie, Theorem 2.1. The many-sorted product argument is proved in Lean. |
| `Ordinary.ObstructionInput` | BBSW, Theorem 22, in the direction from the exclusions to a weak chain. The proof normalises the common diagonal. |
| `Ordinary.NecessityInput` | Bounded pathwidth duality gives a chain on a finite core, as in `th:necessary`. |
| `Ordinary.DalmauEquivalence` | Dalmau’s two directions between pathwidth duality and linear Datalog. `DalmauInput` keeps only the forward direction. |
| `Ordinary.SymInputs` | The linear Datalog plus HM criterion for symmetric Datalog, the HM criterion via st-Con, and the bounded-width characterisation via all affine exclusions. Lean derives the corollary and proves the Horn-to-order minor. |
| `ConservativeCSP.Ordinary.Literature` | The conservative proof uses its one-sorted NU input, the stated consequence of Post’s lattice, Dalmau’s equivalence and the necessity implication on finite cores. |

The algebraic clone formulations use positive finite arities. In the many-sorted proof, closed sets may also be tested with other arities. Root sets and attainable-value sets satisfy this stronger closure directly. Finite chains use natural-number indices with a finite endpoint. Padding after the endpoint has no effect on the identities.

## Authors and licence

Manuel Bodirsky and Florian Starke, Institut für Algebra, TU Dresden. The development was constructed with an automated agent; see [formalization.yaml](formalization.yaml). It is released under the [Apache License 2.0](LICENSE). To cite it, please cite the paper; see [CITATION.cff](CITATION.cff).
