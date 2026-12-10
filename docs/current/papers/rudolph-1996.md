# C1 — Rudolph (1996)

[Primary paper](https://ls11-www.cs.tu-dortmund.de/people/rudolph/publications/papers/icec96.pdf)

| Source result | Hypotheses and intended Lean statement | Verification |
|---|---|---|
| Lemma 1 and Theorem 1 | For each positive ε, a measurable ε-optimal set is absorbing and the homogeneous kernel has a uniform positive entry floor from outside. The failure probability has a geometric bound and the best-objective gap converges completely for any initial distribution, hence almost surely. | Actual homogeneous trajectory marginals, survival contraction, and complete convergence at a fixed target from a Dirac start are verified. The all-ε objective-gap statement and arbitrary initial law remain to be assembled. |
| Theorem 2 | For the source elitist rule and a mutation kernel uniformly bounded below on each ε-optimal set, derive the preceding accessibility and convergence. Section IV also discusses population reinsertion and crossover. | The actual (1+1) mutation-selection Markov kernel, absorbing sublevels, and entry comparison are verified. The source-level specialization and population discussion remain open. |

The paper assumes uniform accessibility. It explicitly distinguishes it
from pointwise positivity on a general search space. No unbounded
Gaussian/Cauchy minorant follows from a positive density. A compact-domain
example would require a separately justified domain and positive-volume
target. It is not a prerequisite for the paper's conditional theorem.

**Proof approach.** Use the actual path law with an
arbitrary initial probability measure, or bind the verified Dirac-start
laws across that measure. Integrate the uniform geometric failure bound
and sum over time. Do this for every ε, identifying outside-sublevel
failure with the best-objective gap event. Countable rational thresholds
give the almost-sure limit. For Theorem 2, use the verified source kernel
entry comparison with the paper's uniform mutation hypothesis. The
population reinsertion case requires an explicit measurable reinsertion
satisfying the stated preservation property.

**Lean status and next dependency.** Reuse the certified homogeneous marginal, geometric survival
and complete-convergence infrastructure. Keep ε-specific accessibility
as a hypothesis of the published theorem.

[Lean evidence](../../../ECRuntimeMOCO/RudolphSourceMutationSelectionKernel.lean) · [Theorem checks](../../../ECRuntimeMOCOTest/RudolphSourceMutationSelectionKernelChecks.lean)
