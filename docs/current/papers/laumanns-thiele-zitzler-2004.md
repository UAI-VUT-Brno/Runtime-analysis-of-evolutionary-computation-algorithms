# M2 — Laumanns–Thiele–Zitzler (2004)

[Primary paper](https://eckartzitzler.ch/img/publications/ltz2004a.pdf)

| Source result | Hypotheses and intended Lean statement | Verification |
|---|---|---|
| Lemma 1 | Algorithm 1 on LOTZ with positive bit length, a uniform initial singleton, a uniform resident parent, and a uniform one-bit flip. The expected time to the first Pareto point is O(n²). | Source-faithful first-Pareto upper bound verified, with an arbitrary singleton start. |
| Lemma 2, expectation | From the first Pareto point, the expected remaining time to the full canonical interval is Θ(n³). | Seeded-interval drift and genuine two-sided cubic bounds verified. Final assembly should match the source's phase boundary and constants explicitly. |
| Lemma 2, early completion | Once the first Pareto point is found, the probability of finishing in fewer than n³/c(n) steps is bounded by the stated (8e/c(n))^(n/2). | Open, M2-B5. The proof's threshold and integer rounding require explicit treatment. |
| Theorem 1 | Expected total LOTZ SEMO runtime Θ(n³), including the initialization evaluation under the evaluation-count convention. | Genuine arbitrary-singleton expected evaluation sandwich verified via `LOTZSourceObjectiveEvaluationCubic`. Final source-level statement and uniform-initialization correspondence remain open. |
| Other paper claims | General partition bounds, COCZ, FEMO/GEMO, scalable mLOTZ/mCOCZ, and multistart variants in §§IV–VI. | Outside the current LOTZ SEMO implementation and still open for full-paper completion. |

The source rejects an offspring with an existing equal objective vector.
This differs from the equal-vector replacement rule used by M3's paper.
The genuine SEMO row includes rejected mutations as self-loops.

**First open critical dependency.** For the early tail, use the actual
interval growth event after the population first reaches its mid-front
size. The conditional one-step growth chance is uniformly bounded in this
region. For a prescribed set of k trial indices its joint success
probability is at most p^k by conditioning on each actual past. Union over
the k-subsets of the trial horizon, then bound the binomial coefficient.
Use the skip-free canonical size at the first mid-front entry and justify
restart at that entry, or sum over its time and archive in the finite
path law. Check even and odd n, the strict time inequality, and the range
where the numeric bound is nontrivial. The interval invariant and the
coarser total growth bound `4/(|P| n)` are verified. The paper's mid-front
bound `4/n²` needs the sharper numerator two. Each available extension
can be proposed only by its unique adjacent canonical parent and its
unique differing bit, since canonical strings at indices `i` and `j`
differ in precisely `|i-j|` coordinates. Use this on the actual finite
parent/bit sum before applying the conditional success-count argument.
Enter at size `⌈n/2⌉` and require `k = n + 1 - ⌈n/2⌉ > n/2`
further growths. For the greatest integer `m < n³/c(n)`, the subset
bound is `choose(m,k) · (4/n²)^k ≤ (4 e m/(k n²))^k` when `m ≥ k`.
With `c(n) > 8e`, this gives the paper's exponent and a strict bound.
Handle `m < k`, `c(n) ≤ 8e`, and small dimensions explicitly. No
independence of trials is assumed.

**Verified supporting result.** M2-B5z (404 declarations audited with zero errors) transports a geometric bound on *late*
completion to the actual first-hitting time. Reuse
`transitionTrajectoryLevelExit_tailMass_eq_finiteLevelSurvival` with
the certified first-hitting-time congruence theorem and an explicitly typed equality for the double-complement target. The
approved statement and check are unchanged. This is a supporting result
for the actual path semantics, distinct from Lemma 2's early-tail claim.

[Lean evidence](../../../ECRuntimeMOCO/LOTZSourceTrajectoryGeometricTail.lean) · [Theorem checks](../../../ECRuntimeMOCOTest/LOTZSourceTrajectoryGeometricTailChecks.lean)
