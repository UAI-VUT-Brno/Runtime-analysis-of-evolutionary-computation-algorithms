# M3 — Covantes Osuna, Gao, Neumann and Sudholt (2020)

[Author manuscript](https://arxiv.org/pdf/1805.01221) · [Journal record](https://eprints.whiterose.ac.uk/id/eprint/131747/)

| Source result | Hypotheses and intended Lean statement | Verification |
|---|---|---|
| Theorem 2.4 | OneMinMax, Algorithm 1, uniform initial bit string, uniform resident parent, uniform one-bit flip, and removal of weakly dominated individuals. The expected time to all n+1 weights is Θ(n² log n). | The reference model's harmonic runtime and asymptotic bounds are verified. Literal source genotype rows, measurable trajectory construction, validity and observable lumpability are verified. Recursive and actual source/model finite-cylinder equalities are verified. Source evaluation-runtime transfer remains open. |
| Theorem 2.5 | LOTZ baseline SEMO takes Θ(n³) expected time, citing M2's post-entry estimate. | Source correspondence tracked with M2. |
| Theorems 5.2, 6.2 and 6.6 | A diversity-favouring measure on non-extreme weights and the source exponential, power-law or full-size tournament selection give O(n log n) for OneMinMax SEMO/GSEMO and O(n²) for LOTZ SEMO/modified GSEMO. Harmonic ranking adds a log n factor. | Open. Formalize the variant-specific good-parent probability, mutation success and the modified GSEMO filter. |
| Theorems 8.1 and 8.6–8.10 | The modified GSEMO HDC rule can keep gaps with constant probability and incur n^Ω(n) time on LOTZ. The paper also gives efficient HDC/NMUAR cases and an asymmetric-reference stagnation example. | Open. Keep HVC reference points, CDC and the distinct parent rules explicit. |

Algorithm 1 can replace a representative at the same objective weight.
The reference model can retain the incumbent. Keep the two genotype
matrices and compare their represented-weight histories from matched
valid starts. The initial evaluation is separate from the offspring steps.

**Proof approach.** M3-B6ab covers unanchored two-step cylinders. M3-B6ac
identifies ordered finite recursive masses for the two genuine matrices.
To identify these with actual path probabilities, restrict each
Ionescu–Tulcea trajectory to the post-initial coordinates. Split the exact
finite path sum at its first transition. The empty constraint has mass one;
the cons step uses the original row and induction. The finite archive
space gives measurability. The fixed initial observed weight agrees by
hypothesis and is kept outside the post-initial list.

**Lean status and next dependency.** `OneMinMaxSourcePathCylinder` implements this bridge
(M3-B6ad, 163 declarations audited with zero errors) using the existing finite-cylinder marginal, finite set-weight
identity and `sum_finiteTrajectory_succ`. Next sum distinct cylinders
for the full-front hitting event, average across uniform singleton starts
and transfer the expected evaluation bounds with the initialization cost.

[Lean evidence](../../../ECRuntimeMOCO/OneMinMaxSourcePathCylinder.lean) · [Theorem checks](../../../ECRuntimeMOCOTest/OneMinMaxSourcePathCylinderChecks.lean)
