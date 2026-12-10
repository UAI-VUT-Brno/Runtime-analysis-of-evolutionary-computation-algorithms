---
paper: boettcher-doerr-neumann-2010
aliases: [P01]
roadmap: ../../roadmap/papers/boettcher-doerr-neumann-2010.md
---

# P01 — Böttcher, Doerr and Neumann: LeadingOnes rates

Coverage reviewed 7 December 2026. A verified counterpart retains the hypotheses
and counting convention of its Lean statement; this is not a claim that the
publication is completely formalized.

## Verified principal chain

- **Fixed-rate uniform-start runtime and optimum scale:**
  [`leadingOnesUniformFirstHittingTimeExpectation_eq_formula`](../../../ECRuntime/LeadingOnesOccupationTotalClosure.lean)
  gives the actual first-hitting-time mean for `0<p<1`.
  [`leadingOnes_fixedRate_unique_optimum`](../../../ECRuntime/LeadingOnesOptimalRate.lean)
  identifies the unique limiting minimizer of `(exp(c)-1)/(2*c^2)`.
- **Actual finite-dimensional optimization and limits:**
  [`leadingOnes_fixedRate_finite_unique_minimum`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  constructs the unique interior optimum for every `n>=2`.
  [`leadingOnes_fixedRate_finite_optima_scaled_tendsto`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  and [`leadingOnes_fixedRate_finite_optimalCost_tendsto`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  connect the same chosen rates and actual finite means to the limiting optimum.
  [`leadingOnes_fixedRate_source_precision`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  certifies the rounded scale `1.5936` and coefficient `0.77207`.
- **Source Lemma 1, Theorem 2 and Lemma 3:**
  [`leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint`](../../../ECRuntime/AdaptiveLeadingOnesJointSuffix.lean)
  proves the full deterministic-time joint suffix law on exact-score fibers.
  [`leadingOnesAdaptive_scoreFiber_runtime_eq`](../../../ECRuntime/AdaptiveLeadingOnesScoreFiberRuntime.lean)
  proves the genuine score-conditioned remaining runtime, and
  [`leadingOnesAdaptive_scoreFiber_runtime_recurrence`](../../../ECRuntime/AdaptiveLeadingOnesSourceRecurrence.lean)
  proves the source recurrence. Admissible stationary score-dependent schedules
  and positive nonterminal exit hazards are explicit; finiteness is derived.
  Deterministic-time fiber symmetry is distinct from stopping-time independence.
- **Optimal adaptive schedule, source Theorem 4:**
  [`leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal`](../../../ECRuntime/LeadingOnesOptimalAdaptiveSchedule.lean)
  compares the actual uniform-start mean against all stationary schedules in
  `[0,1]`, including competitors with infinite mean. The schedule is
  `p_i=1/(i+1)` for score `i`, including `p_0=1`.
  [`leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum`](../../../ECRuntime/LeadingOnesOptimalAdaptiveSchedule.lean)
  gives its exact mean. History-dependent or randomized controllers are outside
  this optimality claim.
- **Source Theorems 5–6 and asymptotic comparison:**
  [`leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  gives `e*(n^2-n)/4 <= E[T] <= e*(n^2+n)/4` for actual mutation iterations.
  [`leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  proves the limit `e/4`.
  [`leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  proves eventual strict improvement over every fixed positive scale.

## Source qualifications

1. The source's standard-to-optimal fixed-rate improvement of 16/16.1% conflicts
   with the verified strict 10–11% interval for that baseline; see
   [`leadingOnes_fixedRate_optimum_relativeImprovement_bounds`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean).
2. Printed `0.77201` is not the certified nearest-five-decimal rounding `0.77207`.
   No unspecified tolerance for the paper's approximation symbol is invented.
3. The declared open rate domain omits the optimal adaptive rate-one endpoint at
   score zero; the inclusive Lean model supplies this endpoint explicitly.
4. For `n=1`, the fixed-rate mean `1/(2p)` has no attained minimum on `(0,1)`.
   Finite optimizer statements require `n>=2`; this does not affect their limits.

The corrected principal chain is verified. These qualifications prevent an
unqualified literal-paper completion claim. Combined statement/witness checks
are in `ECRuntimeTest/P01StatementPins.lean`; its transitive axiom guards are in
`ECRuntimeTest/P01AxiomAudit.lean`.
