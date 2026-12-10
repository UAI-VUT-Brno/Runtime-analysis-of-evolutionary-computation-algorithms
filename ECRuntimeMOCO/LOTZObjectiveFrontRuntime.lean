import ECRuntimeMOCO.LOTZSeededPolynomialRuntime
import ECRuntime.GenericTargetRuntimeAntitonicity

/-!
# M2 / Stage 632: polynomial runtime for the objective-space LOTZ front

Earlier certificates bound the hitting time of a set defined by canonical
*genotypes*. The source paper formulates its Pareto front in objective space.
This module proves the target inclusion and transports the already certified
seeded runtime bound through stochastic target antitonicity. It does not
assume that arbitrary noncanonical starting populations are seeded.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The actual source-facing target: all `n+1` canonical Pareto objective
vectors are represented among the genotypes of the SEMO population. -/
def lotzFullObjectiveTarget {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | lotzFullFront (n := n) (lotzImage population)}

/-- Full canonical-genotype coverage implies the actual objective-space
Pareto front. The converse is not silently assumed. -/
theorem lotz_fullCanonical_subset_fullObjective {n : Nat} :
    (lotzFullCanonicalTarget (n := n)) ⊆ lotzFullObjectiveTarget := by
  intro population hfull
  change lotzFullFront (n := n) (lotzImage population)
  intro k hk
  exact Finset.mem_image.mpr
    ⟨canonicalLOTZ n k, hfull k hk, lotz_canonicalLOTZ n k hk⟩

/-- The expected time for actual LOTZ SEMO to cover the full Pareto front
in *objective space* is at most the certified canonical-deficit certificate,
provided the initial population is seeded and LeadingOnes-unique. -/
theorem lotzSEMO_seeded_runtimeSup_fullObjective_le_polynomial
    {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : lotzSeededValid start) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullObjectiveTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzMissingCanonicalReal start) := by
  classical
  exact (ECRuntime.proposed_runtimeSup_antitone_target
    (semoTotalTransition lotz)
    (semoTotalTransition_stochastic lotz)
    lotzFullCanonicalTarget lotzFullObjectiveTarget
    lotz_fullCanonical_subset_fullObjective start).trans
      (lotzSEMO_seeded_runtimeSup_fullCanonical_le_polynomial
        hn start hstart)

end ECRuntimeMOCO
