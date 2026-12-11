---
paper: buzdalov-et-al-2020
aliases: [P07]
roadmap: ../../roadmap/papers/buzdalov-et-al-2020.md
---

# P07 — Buzdalov, Doerr, Doerr and Vinokurov: fixed targets (~40%)

**Verified headline results and subcases**

1. **Paper Lemma 3 (binomial/harmonic identity):**
   [`proposed_binomialHarmonicAverage_closedForm`](../../../ECRuntime/BinomialHarmonicAverageClosedForm.lean)
   proves `2⁻ⁿ Σ_k binom(n,k) H_k = H_n - Σ_{j=1}^n 1/(j2^j)`.
2. **Paper Theorem 5, RLS/OneMax subcase:**
   [`rlsLinear_fixedTarget_runtimeSup_eq`](../../../ECRuntime/RLSFixedTarget.lean)
   proves `n(H_d - H_r)` from `d` zero bits to a target with at most `r`;
   [`proposed_strictMonotoneRLS_fixedTarget_runtimeReal_allInitialStates`](../../../ECRuntime/RLSStrictMonotoneFixedTargetExact.lean)
   extends this to the stated coordinate-monotone fitness class.
3. **Paper Theorem 4, fixed-rate LeadingOnes uniform-start subcase:**
   [`proposed_leadingOnes_uniformFixedTarget_mean_eq_levelSum`](../../../ECRuntime/LeadingOnesFixedTargetCandidate.lean),
   plus target monotonicity and increment/curvature lemmas in
   [`LeadingOnesFixedTargetMeanMonotone.lean`](../../../ECRuntime/LeadingOnesFixedTargetMeanMonotone.lean)
   and [`LeadingOnesFixedTargetIncrement.lean`](../../../ECRuntime/LeadingOnesFixedTargetIncrement.lean).
4. **Additional restricted fixed-target lower bounds:**
   [`proposed_oneMaxEA_thresholdRuntime_ge_excessZeroCount_div_np`](../../../ECRuntime/OneMaxEAThresholdRuntimeLower.lean)
   and [`proposed_unaryOneMax_thresholdRuntime_ge_excessZeroCount_div_meanRadius`](../../../ECRuntime/UnaryOneMaxThresholdRuntimeLower.lean).
   These do not prove the entire paper's general mutation-operator theorems.

**Not yet verified headline families**

- **Full Theorems 4 and 5** across all operators, initialization classes,
  mutation rates and parameter ranges treated in the source.
- Paper-wide **generic fixed-target fitness-level bounds**, population/
  multi-individual cases, and applications outside the certified OneMax/RLS
  and fixed-rate LeadingOnes subfamilies.
- Matching **all sharp constants, lower and upper bounds and distributional
  conclusions** in the source's broad fixed-target analysis.

Unapproved counterparts for many of these families exist (below); until their
statements are approved, these items stay open.

## Unapproved counterparts, merged 11 December 2026 (not counted)

These theorems entered `main` with the P01/P07/P10 continuation merge (see
[`history/repository.md`](../../history/repository.md)). They compile with the
standard axioms only and have pins and witnesses in
`ECRuntimeTest/P07StatementPins.lean` and `ECRuntimeTest/P07AxiomAudit.lean`, but their
statements have **no recorded maintainer approval**, and the roadmap file quotes no
result of the paper to check them against. The source numbering T1–T16, C1 and the
status descriptions are the branch author's, not audited. None is counted in the
estimate above. Each retains the hypotheses and counting convention of its Lean
statement.

A *corrected* counterpart proves a modified statement, not the printed one. The drift
counterparts (T8–T11, T13, C1) assume drift conditioned on the full process history
(a filtration `F t`), which is stronger than a current-state drift hypothesis; they
use Mathlib's conditional expectation and hitting times, so no conditioning step is
encoded informally.

| Source result | Counterpart and qualifications | Lean counterpart |
|---|---|---|
| T1 | Corrected full-history initialized fitness-level upper bound; positive rates and reciprocal `p_j` sums. | [`adapted_fitnessLevels_conditionalRuntime_upper`](../../../ECRuntime/FitnessLevelHistory.lean) |
| T2 | Open. The branch author states that the intended reciprocal-`u_j` correction does not follow from the printed upper envelopes; **the counterexample is not recorded** in the repository. | — |
| T3 | Corrected refined full-history upper bound; lower transition bounds, viscosity and rate regularity are explicit. | [`adapted_refinedFitnessLevels_conditionalRuntime_upper`](../../../ECRuntime/FitnessLevelHistory.lean) |
| T4 | Fixed-target LeadingOnes laws: standard/RLS, resampling, shifted and fast mutation. The fast normalizer follows sampling semantics; the branch author reports a discrepancy with the printed normalizer. | [`leadingOnes_unary_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/LeadingOnesUnaryOccupation.lean); [`resamplingBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/ResamplingBitMutation.lean); [`shiftedBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/ShiftedBitMutation.lean); [`fastBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/FastBitMutation.lean) |
| T5 | Unary-unbiased worst-start (all-zeros) and uniform-start OneMax bounds, with positive singleton mass and the stated integer target domains; even-dimensional and floor/ceiling all-dimensional conventions are distinguished. | [`oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic`](../../../ECRuntime/OneMaxUnaryFixedTargetHarmonic.lean); [`oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper`](../../../ECRuntime/OneMaxUnaryAllDimensionSharpUniformTarget.lean) |
| T6 | Finite uniform-start OneMax lower bound in the source small-mutation regime, counted in mutation iterations. | [`oneMax_source_uniformFixedTarget_runtimeMean_lower`](../../../ECRuntime/OneMaxSourceRuntimeLower.lean) |
| T7 | Population-kernel bound for all starts and explicit valid-worst replacement policies. The evaluation count is the iteration bound plus the `μ` initial evaluations, a counting convention rather than a separate result. | [`MuPlusOne.policyTransition_source_evaluationBound`](../../../ECRuntime/MuPlusOnePopulation.lean) |
| T8 | First-hit extended budget and ordinary residual bound; full-history drift and fixed-time integrability; the ordinary form adds terminal integrability and derives runtime integrability. | [`adapted_firstHit_conditionalRuntime_le_extendedBudget`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_firstHit_conditionalRuntime_le_residual`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T9 | Extended lower budget and threshold-only counterpart. Both assume a bound `c` on the conditional expected step size (`habs`). Masked before-hit steps and source ordinary-expectation regularity remain distinct. | [`adapted_firstHit_conditionalRuntime_ge_extendedBudget`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_firstHit_conditionalRuntime_ge_threshold`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T10 | Strict-threshold multiplicative bound with positive threshold/drift, full-history conditioning, fixed-time coordinate integrability and nonnegativity through the hit. | [`adapted_strictFirstHit_multiplicative_conditionalRuntime_upper`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T11 | Variable-drift bound for a nonnegative threshold and positive nondecreasing drift function; fixed-time coordinate integrability is explicit. | [`adapted_strictFirstHit_variable_conditionalRuntime_upper`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T12 | Open. The branch author states that current-state drift alone does not justify the conclusion conditioned on the initial state; **the bounded-path counterexample is not recorded** in the repository. | — |
| T13 | Overshoot budget and qualified ordinary residual; real threshold and full-history drift; the ordinary endpoint adds terminal integrability. | [`adapted_strictFirstHit_variable_conditionalRuntime_overshoot`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_strictFirstHit_variable_conditionalRuntime_residual`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| C1 | Residual for every positive source infimum, including gapless domains. The printed zero-infimum formula is undefined. | [`adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T14 | Uniform-start graph bound for finite connected indexed ambient graphs, nonnegative weights, penalty above total weight, `m>=2`, `1<=k<=m`, and positive singleton rate; counts iterations. | [`edgeSubset_uniform_fixedTarget_runtimeMean_upper`](../../../ECRuntime/GraphConnectivityMutation.lean) |
| T15 | Unrestricted formulation: open. The branch author states it admits a suboptimal absorbing cycle; **that construction is not recorded** in the repository. Named-law and pair-only subfamilies have counterparts below. | MST subcases below |
| T16 | Finite two-logarithm display for uniform-start standard-bit MAX OneMax: `n>=4096`, `2n/3<k<n`, explicit error constant 1; counts iterations. | [`oneMax_source_T16_uniformRuntimeMean_lower`](../../../ECRuntime/OneMaxSourceRuntimeLower.lean) |

### MST subcases

The genotype/selection model retains every mutation radius and literal TREE stopping.
Indexed coordinates represent the supplied graph edges; the theorems require distinct
nonloop edges, positive integer weights and a penalty above the total edge weight.

- **Optimum-tree bounds, `m>=2`**, for standard independent-bit and zero-to-two
  mutation, including initialization:
  [`edgeSubset_independent_integer_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean)
  and [`edgeSubset_zeroToTwo_integer_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean).
- **Integer threshold bounds, `m>=4`** and a bounded threshold `k`:
  [`edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean)
  and [`edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean).
- The one-heavy/unit-others subfamily for both named laws and all natural thresholds:
  [`edgeSubset_standard_oneHeavy_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean).
- [`edgeSubset_exists_pair_log_surplus`](../../../ECRuntime/GraphConnectivityMutation.lean)
  and [`edgeSubset_positiveTreeReturnBudget_occupation_identity`](../../../ECRuntime/GraphConnectivityMutation.lean)
  are supporting results, not the general published runtime theorem.
- Open: the per-law finite TREE-return charge for arbitrary positive integer weights
  outside the calibrated ranges, compatible cyclic occupation, TREE payment and
  physical startup. Unit-gap integer threshold results do not extend to arbitrary real
  weights. The older weighted-deletion numeric draft remains unpromoted.

Mutation iterations, zero-based raw query indices and physical initial evaluations are
separate counts. No whole-paper completion is asserted.
