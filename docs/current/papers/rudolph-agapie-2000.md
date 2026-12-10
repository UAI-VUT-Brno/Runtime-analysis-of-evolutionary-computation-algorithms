# M1 — Rudolph–Agapie (2000)

[Primary paper](https://ls11-www.cs.tu-dortmund.de/people/rudolph/publications/papers/cec00.pdf)

| Source result | Hypotheses and intended Lean statement | Verification |
|---|---|---|
| Proposition 1, VV | A finite homogeneous irreducible observation chain on batches, with initial archive equal to the nondominated subset of the initial batch and update by nondominated union. The symmetric difference between the archive's objective image and the true front converges to zero almost surely and in mean. | True trajectory, conditional next-state and joint conditional prefix laws verified. Block contraction and exact archive assembly are open. |
| Proposition 2, AR1 | The same observation-chain assumptions, with capacity-limited archive updates as specified in §3.2. Prove convergence of Pareto coverage and of archive size to the minimum of capacity and front size, in both modes. | Open. |
| Proposition 3, PR | A positive homogeneous archive-to-offspring transition matrix and the unbounded nondominated union update. Prove full-front symmetric-difference convergence in both modes. | Open. |
| Proposition 4, AR2 | A positive homogeneous archive-to-offspring matrix and the source capacity-limited update. Prove coverage and archive-size convergence in both modes. | Open. |

The VV chain generates batches from the previous batch. PR and AR2 generate
offspring from the archive and require their own transition models. No
aperiodicity or block independence is needed for VV.

**Proof approach.** Under the genuine time-zero law, apply
`Kernel.partialTraj_compProd_traj` to the joint past/continuation measure.
Map the continuation to the prefix through `t + m` with
`Measure.compProd_map` and `Kernel.traj_map_frestrictLe`. Conditional-kernel
uniqueness identifies the full prefix law given the past. Finite discrete
batch spaces are standard Borel and nonempty. Irreducibility is used only
when applying the verified positive window bound.

**Lean status and next dependency.** `VVActualConditionalFiniteBlock` implements this identity
(M1-B4d, 105 declarations audited with zero errors). The next dependency is to evaluate the conditional kernel on
window nonvisit, apply the uniform bound and multiply by the past survival
indicator before integration. Iterate by the tower law. Then prove
permanent retention of a global minimal objective value and eliminate
every dominated archive value once the front is covered. Boundedness
gives mean convergence after the almost-sure result. The initial-batch
and distance conventions remain part of M1-B5.

[Lean evidence](../../../ECRuntimeMOCO/VVActualConditionalFiniteBlock.lean) · [Theorem checks](../../../ECRuntimeMOCOTest/VVActualConditionalFiniteBlockChecks.lean)
