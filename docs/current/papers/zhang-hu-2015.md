# C2 — Zhang–Hu (2015)

[Primary paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC4556928/pdf/)

| Source result | Hypotheses and intended Lean statement | Verification |
|---|---|---|
| Lemmas 7 and 9 | Algorithm 1 is a Markov population process and the ε-optimal population set is absorbing. Each of k parents makes one mutant and selection uses 2k contestants, q distinct opponents per contestant and k survivors. | The fixed-parent joint batch/tournament laws and tagged survivors are verified. Parent-variable measurability is open. The certified tied-best loss witness refutes universal support retention. |
| Theorem 11 and Corollaries 12–13 | Mean first-hitting-time series and bounds for the absorbing process under the stated entry assumptions. | Generic machinery is available. The EP instantiation remains open. |
| Theorems 14 and 16 | In the box [-b,b]^d, constant positive scale σ and Gaussian/Cauchy mutations yield a one-offspring ε-target entry bound optimized at σ = 2b. Part (3) claims population entry with batch bound 1 − (1 − p)^k after selection. | Parent-centered batch and joint tournament mechanics verified. Source density constants and the post-tournament entry transfer require independent proof. |
| Corollaries 15 and 17 | Limiting ε-target occupancy one and mean hitting time bounded by (1 − initial occupancy) divided by the certified entry floor. | Open. The proof uses the unverified absorption claim. |

Use the approved orientation `fitness = -objective`. A fixed scale is
the hypothesis of the runtime theorems; no adaptive scale update is
needed. The source's box and the unbounded offspring distributions need
a verified boundary rule before claiming a box-valued Markov kernel.
Theorem 16's displayed part (3) and its appendix use opposing event and
conditioning directions. The appendix also derives the Cauchy
density formula with π^d and (σ + 4b²/σ)^d, which should be pinned before
reusing the printed statement. The finite tied-best counterexample is a
support-level result; determine separately whether a loss event persists
on a positive-measure region of the continuous source process. A concrete
route uses a positive-volume optimal plateau for two parents and three
offspring regions with ordered, worse scores realizing the existing
six-contestant witness. Positive box-interior mutation probabilities
and the legal joint opponent draw then give positive aggregate loss
mass. Conversely, an atomless objective pushforward and distinct
initial parent scores could make the certified unique-best retention
argument applicable almost surely. Those conditions need separate proof
and are stronger than the source's measurable-objective assumptions.

**Proof approach.** Form one centered noise array from
the existing independent Gaussian/Cauchy batch, translate coordinates by
their parent, and use the measurable score comparison on the joined
contestant array. Transport the joint batch and survivor-index law to
tagged output with `Kernel.map`, `Kernel.prod` and `Kernel.comp`. Validate
its equality to the certified fixed-parent rows via measure pushforward.
For Gaussian coordinates use `gaussianReal_map_add_const` and
`Measure.pi_map_pi`. For Cauchy coordinates reuse the translated law
and its rectangle formula from `IndependentTranslatedCauchyProduct`.
A product of batch and index marginals would erase the dependence. After
the parent-variable Borel kernel, prove the exact selected-entry/retention
property or formulate a corrected first-hitting result using a killed
process and justified hypotheses.

[Lean evidence](../../../ECRuntimeMOCO/CauchyTournamentNonabsorbingTies.lean) · [Theorem checks](../../../ECRuntimeMOCOTest/CauchyTournamentNonabsorbingTiesChecks.lean)
