---
paper: boettcher-doerr-neumann-2010
aliases: [P01]
roadmap: ../../roadmap/papers/boettcher-doerr-neumann-2010.md
---

# P01 — Böttcher, Doerr and Neumann: LeadingOnes fixed and adaptive rates (~85%)

**Verified headline results**

1. **Exact uniform-initial expected optimization time at a fixed rate
   `0 < p < 1`.**
   [`leadingOnesUniformFirstHittingTimeExpectation_eq_formula`](../../../ECRuntime/LeadingOnesOccupationTotalClosure.lean)
   identifies the genuine first-hitting-time mean with the fixed-rate formula;
   [`leadingOnesUniformFirstHittingTimeExpectation_scaledMutationRate_eq_formula`](../../../ECRuntime/LeadingOnesScaledRate.lean)
   gives its scaled-rate version.
2. **Asymptotic fixed-rate leading coefficient and optimal fixed scale.**
   [`leadingOnes_scaled_fixedRate_limit`](../../../ECRuntime/LeadingOnesOptimalRate.lean)
   proves the coefficient `(exp(c)-1)/(2c²)` for `p=c/n`;
   [`leadingOnes_fixedRate_unique_optimum`](../../../ECRuntime/LeadingOnesOptimalRate.lean)
   gives a scale `c` with `1<c<2` that minimizes the coefficient over all `c>0` and is
   the unique root of `(2-c)exp(c)=2` in `(1,2)`. Uniqueness of the minimizer itself
   follows mathematically but is not part of the stated theorem.
3. **Exact expected runtime for genuine level-dependent adaptive mutation.**
   [`proposed_leadingOnesAdaptive_uniformTrajectoryRuntime_eq_halfSum`](../../../ECRuntime/AdaptiveLeadingOnesTrajectoryRuntimeAssembly.lean)
   and [`proposed_leadingOnesAdaptive_uniformRuntime_eq_levelSum`](../../../ECRuntime/AdaptiveLeadingOnesExactUniformRuntime.lean)
   certify, under the stated interior schedule assumptions,
   `E[T] = (1/2) Σ_{i=0}^{n-1} (p_i(1-p_i)^i)⁻¹`. The historical `proposed_`
   prefix does **not** mean the imported theorem remains conjectural.
4. **Optimal fitness-dependent rate and global schedule comparison.**
   [`proposed_leadingOnes_positiveLevelExit_uniqueMaximizer`](../../../ECRuntime/AdaptiveLeadingOnesUniquePositiveLevelOptimizer.lean)
   identifies `p_i=1/(i+1)` at positive levels;
   [`proposed_leadingOnes_referenceOptimal_uniformRuntime_equality_iff`](../../../ECRuntime/LeadingOnesStrictPositivePolicyOptimality.lean)
   certifies equality rigidity; see also
   [`proposed_leadingOnesAdaptive_uniformRuntime_antitone_exitMass`](../../../ECRuntime/AdaptiveLeadingOnesScheduleExitComparison.lean).
5. **Boundary behavior of the optimum.**
   [`proposed_leadingOnes_referenceRuntime_boundaryInfimum`](../../../ECRuntime/LeadingOnesBoundaryRuntimeInfimum.lean)
   and [`proposed_leadingOnes_referenceExitCost_sum_boundaryTendsto`](../../../ECRuntime/LeadingOnesReferenceExitCostBoundaryTendsto.lean)
   give the level-zero boundary infimum and finite reference-cost limit.

**Not yet verified in the same source-paper form**

- An **explicit asymptotic theorem** for the optimized adaptive schedule of
  the form `E[T_opt]/n² → C_adapt` with the paper's approximately `0.68`
  constant, followed by its numerical comparison with the best fixed-rate
  `~0.77 n²` coefficient. Unapproved counterparts exist (below); until their
  statements are approved this item stays open.
- A version-specific check of **all secondary publication corollaries and
  boundary/initialization conventions**. The certified results are substantial
  but not a literal transcription of every result in the proceedings paper.

## Unapproved counterparts, merged 11 December 2026 (not counted)

These theorems entered `main` with the P01/P07/P10 continuation merge (see
[`history/repository.md`](../../history/repository.md)). They compile with the
standard axioms only and have pins and witnesses in
`ECRuntimeTest/P01StatementPins.lean` and `ECRuntimeTest/P01AxiomAudit.lean`, but their
statements have **no recorded maintainer approval**, and the roadmap file quotes no
numbered result of the paper to check them against. Source theorem and lemma numbers
below are the branch author's attribution, not audited. They are therefore not
counted in the estimate above. Each retains the hypotheses and counting convention of
its Lean statement.

- **Finite-dimensional fixed-rate optimization and limits:**
  [`leadingOnes_fixedRate_finite_unique_minimum`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  constructs the unique interior optimum for every `n>=2`.
  [`leadingOnes_fixedRate_finite_optima_scaled_tendsto`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  and [`leadingOnes_fixedRate_finite_optimalCost_tendsto`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  connect the same chosen rates and actual finite means to the limiting optimum.
  [`leadingOnes_fixedRate_source_precision`](../../../ECRuntime/LeadingOnesFiniteStationaryRate.lean)
  certifies the rounded scale `1.5936` and coefficient `0.77207`.
- **Attributed to source Lemma 1, Theorem 2 and Lemma 3:**
  [`leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint`](../../../ECRuntime/AdaptiveLeadingOnesJointSuffix.lean)
  proves the deterministic-time joint suffix law on exact-score fibers.
  [`leadingOnesAdaptive_scoreFiber_runtime_eq`](../../../ECRuntime/AdaptiveLeadingOnesScoreFiberRuntime.lean)
  proves the score-conditioned remaining runtime, and
  [`leadingOnesAdaptive_scoreFiber_runtime_recurrence`](../../../ECRuntime/AdaptiveLeadingOnesSourceRecurrence.lean)
  the recurrence. Admissible stationary score-dependent schedules are explicit;
  finiteness is derived. Both runtime theorems assume a positive exit hazard at
  **every** nonterminal level, including levels a run from the given start never
  visits, so they do not apply to schedules with zero hazard there. Deterministic-time
  fiber symmetry is distinct from stopping-time independence.
- **Attributed to source Theorem 4, optimal adaptive schedule:**
  [`leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal`](../../../ECRuntime/LeadingOnesOptimalAdaptiveSchedule.lean)
  compares the actual uniform-start mean against all stationary schedules in
  `[0,1]`, including competitors with infinite mean. The schedule is
  `p_i=1/(i+1)` for score `i`, including `p_0=1`.
  [`leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum`](../../../ECRuntime/LeadingOnesOptimalAdaptiveSchedule.lean)
  gives its exact mean. History-dependent or randomized controllers are outside
  this optimality claim.
- **Finite enclosure and asymptotic comparison:**
  [`leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  gives `e*(n^2-n)/4 <= E[T] <= e*(n^2+n)/4` for actual mutation iterations. Its own
  doc comment ties it to the enclosure announced on printed page 2; whether it
  corresponds to source Theorems 5–6 depends on the body's schedule indexing, which
  is **not yet settled**.
  [`leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  proves the limit `e/4`.
  [`leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
  proves eventual strict improvement over every fixed positive scale.

**Apparent source discrepancies, pending quotation.** No text of the paper is on file,
so the following are recorded as discrepancies to check, not as established errors in
the paper:

1. The branch author reports a source figure of 16/16.1% for the standard-to-optimal
   fixed-rate improvement.
   [`leadingOnes_fixedRate_optimum_relativeImprovement_bounds`](../../../ECRuntime/LeadingOnesOptimalAdaptiveAsymptotics.lean)
   proves a strict 10–11% interval for the asymptotic coefficient ratio; the two agree
   only if the paper uses a different baseline or ratio.
2. The branch author reports a printed coefficient `0.77201`; the certified
   nearest-five-decimal rounding is `0.77207`.

**Model qualifications.** The declared open rate domain omits the optimal adaptive
rate-one endpoint at score zero; the inclusive Lean model supplies it explicitly. For
`n=1` the fixed-rate mean `1/(2p)` has no attained minimum on `(0,1)`, so finite
optimizer statements require `n>=2`; this does not affect their limits.
