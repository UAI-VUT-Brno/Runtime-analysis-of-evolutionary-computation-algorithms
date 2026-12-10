---
paper: buzdalov-et-al-2020
aliases: [P07]
roadmap: ../../roadmap/papers/buzdalov-et-al-2020.md
---

# P07 — Buzdalov, Doerr, Doerr and Vinokurov: fixed targets

Coverage reviewed 7 December 2026. A verified counterpart retains the hypotheses
and counting convention of its Lean statement; this is not a claim that the
publication is completely formalized.

## Principal-result inventory

The inventory has 17 main families (T1–T16 and C1; T5 branches count once).
Fourteen have corrected or domain-qualified main counterparts. This is counterpart
breadth, not literal-paper completion or an estimate of remaining proof effort.

| Source result | Status and qualifications | Lean counterpart |
|---|---|---|
| T1 | Corrected full-history initialized fitness-level upper bound; positive rates and reciprocal `p_j` sums. | [`adapted_fitnessLevels_conditionalRuntime_upper`](../../../ECRuntime/FitnessLevelHistory.lean) |
| T2 | The intended reciprocal-`u_j` correction does not follow from the printed upper envelopes. Mathematical counterexample recorded; not Lean-refuted. | Open/obstructed |
| T3 | Corrected refined full-history upper bound; lower transition bounds, viscosity and rate regularity are explicit. | [`adapted_refinedFitnessLevels_conditionalRuntime_upper`](../../../ECRuntime/FitnessLevelHistory.lean) |
| T4 | Actual fixed-target LeadingOnes laws: standard/RLS, resampling, shifted and fast mutation. The fast normalizer follows sampling semantics, with the printed discrepancy explicit. | [`leadingOnes_unary_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/LeadingOnesUnaryOccupation.lean); [`resamplingBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/ResamplingBitMutation.lean); [`shiftedBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/ShiftedBitMutation.lean); [`fastBitLaw_uniformFixedTarget_runtimeMean_eq`](../../../ECRuntime/FastBitMutation.lean) |
| T5 | Actual unary-unbiased worst-start and uniform-start OneMax bounds, with positive singleton mass and the stated integer target domains. Sharp source even-dimensional subcase and corrected floor/ceiling all-dimensional asymptotic convention distinguished. | [`oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic`](../../../ECRuntime/OneMaxUnaryFixedTargetHarmonic.lean); [`oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper`](../../../ECRuntime/OneMaxUnaryAllDimensionSharpUniformTarget.lean) |
| T6 | Finite actual uniform-start OneMax lower bound in the source small-mutation regime; mutation-iteration strengthening. | [`oneMax_source_uniformFixedTarget_runtimeMean_lower`](../../../ECRuntime/OneMaxSourceRuntimeLower.lean) |
| T7 | Finite source evaluation display for the actual population kernel, all starts and explicit valid-worst replacement policies; includes initialization. | [`MuPlusOne.policyTransition_source_evaluationBound`](../../../ECRuntime/MuPlusOnePopulation.lean) |
| T8 | Actual first-hit extended budget and ordinary residual bound. Full-history drift and fixed-time integrability; the ordinary form explicitly adds terminal integrability and derives runtime integrability. | [`adapted_firstHit_conditionalRuntime_le_extendedBudget`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_firstHit_conditionalRuntime_le_residual`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T9 | Extended lower budget and threshold-only counterpart. Masked before-hit steps and source ordinary-expectation regularity remain distinct. | [`adapted_firstHit_conditionalRuntime_ge_extendedBudget`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_firstHit_conditionalRuntime_ge_threshold`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T10 | Strict-threshold multiplicative bound with positive threshold/drift, full-history conditioning, fixed-time coordinate integrability and nonnegativity through the hit. | [`adapted_strictFirstHit_multiplicative_conditionalRuntime_upper`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T11 | Variable-drift bound for a nonnegative threshold and positive nondecreasing drift function; fixed-time coordinate integrability is explicit. | [`adapted_strictFirstHit_variable_conditionalRuntime_upper`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T12 | Current-state drift alone does not justify the conclusion conditioned on the initial state. Bounded-path mathematical counterexample; not Lean-refuted. | Open/obstructed |
| T13 | Actual overshoot budget and qualified ordinary residual; real threshold and full-history drift. Ordinary endpoint explicitly adds terminal integrability. | [`adapted_strictFirstHit_variable_conditionalRuntime_overshoot`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean); [`adapted_strictFirstHit_variable_conditionalRuntime_residual`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| C1 | Actual residual for every positive source infimum, including gapless domains. The printed zero-infimum formula remains undefined. | [`adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos`](../../../ECRuntime/GenericDriftLowerFiniteHorizonResearch.lean) |
| T14 | Actual uniform-start graph bound for finite connected indexed ambient graphs, nonnegative weights, penalty above total weight, `m>=2`, `1<=k<=m`, and positive singleton rate; counts iterations. | [`edgeSubset_uniform_fixedTarget_runtimeMean_upper`](../../../ECRuntime/GraphConnectivityMutation.lean) |
| T15 | Unrestricted mutation-law formulation admits a suboptimal absorbing cycle. Named-law and pair-only subfamilies are verified; unrestricted and general outside-calibration named-law claims remain open. | Qualified subcases below |
| T16 | Principal finite two-logarithm display for actual uniform-start standard-bit MAX OneMax: `n>=4096`, `2n/3<k<n`, explicit error constant 1; counts iterations. | [`oneMax_source_T16_uniformRuntimeMean_lower`](../../../ECRuntime/OneMaxSourceRuntimeLower.lean) |

## MST subcases and remaining boundary

The genotype/selection model retains every mutation radius and literal TREE
stopping. Indexed coordinates represent the supplied graph edges; source simple
examples require distinct nonloop edges. Component priority uses a penalty above
total nonnegative edge weight.

- Pair-only positive-integer threshold bounds, standard independent-bit and
  zero-to-two exact-optimum bounds, and calibrated source threshold families
  include explicit query/physical initialization conventions. See
  [`edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean)
  and [`edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean).
  Their threshold and dimension hypotheses are part of the claims.
- The dominant one-heavy/unit-others source subfamily is verified for both named
  laws and all natural thresholds, including physical initialization:
  [`edgeSubset_standard_oneHeavy_physical_runtime_bound`](../../../ECRuntime/GraphConnectivityMutation.lean).
- [`edgeSubset_exists_pair_log_surplus`](../../../ECRuntime/GraphConnectivityMutation.lean)
  and [`edgeSubset_positiveTreeReturnBudget_occupation_identity`](../../../ECRuntime/GraphConnectivityMutation.lean)
  are supporting results, not the general published runtime theorem.
- The first remaining mathematical gap is the actual per-law finite TREE-return
  charge for arbitrary positive integer weights outside calibrated ranges.
  Compatible cyclic occupation, TREE payment and physical startup remain open.
  The older weighted-deletion numeric draft remains unpromoted.

## Source correspondence limits

T1/T3 index corrections, T5 odd-dimensional harmonics, T4's fast normalizer,
T7's unspecified tie row, and drift theorems' history/regularity requirements
remain explicit. T2/T12 and unrestricted T15 have documented mathematical
obstructions; these are not claimed as Lean refutations. Named standard mutation
families are not refuted by the unrestricted T15 counterexample. Unit-gap integer
threshold results do not silently extend to arbitrary real weights. Mutation
iterations, zero-based raw query indices and physical initial evaluations are
separate counts. No unqualified whole-paper completion is asserted.

Statement/witness checks are in `ECRuntimeTest/P07StatementPins.lean`; transitive
axiom guards are in `ECRuntimeTest/P07AxiomAudit.lean`.
