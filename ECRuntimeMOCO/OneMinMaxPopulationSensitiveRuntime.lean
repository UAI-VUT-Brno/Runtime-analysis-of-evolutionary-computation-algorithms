import ECRuntimeMOCO.OneMinMaxInitialDeficitRuntime
import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3 / Covantes Osuna et al., Stage 583: initial population size matters

The genuine SEMO runtime certificate can be expressed in terms of the
number of distinct genotypes stored initially, not an auxiliary weight
set. This is exact for weight-unique populations and improves the coarse
n-cubic envelope when several different weights have been discovered.
The tight harmonic bound is still open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- In a valid SEMO population, unrepresented levels equal the number
of possible OneMinMax levels minus the initial number of parents. -/
theorem oneMinMaxMissingCount_eq_front_sub_population_card {n : Nat}
    (start : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid start) :
    oneMinMaxMissingCount start = n + 1 - start.card := by
  unfold oneMinMaxMissingCount
  rw [← oneMinMaxWeightUnique_card_eq start hvalid.2]

/-- Actual expected full-front discovery time reflects the initial
archive cardinality rather than the worst-case number of missing levels. -/
theorem oneMinMaxSEMO_runtimeSup_le_initial_population_size {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget start ≤
      ENNReal.ofReal
        (((n + 1 : Nat) : Real) * (n : Real) *
          ((n + 1 - start.card : Nat) : Real)) := by
  have h := oneMinMaxSEMO_runtimeSup_completeFront_le_initial_deficit
    hn start hvalid
  rw [oneMinMaxMissingCount_eq_front_sub_population_card start hvalid] at h
  exact h

end ECRuntimeMOCO
