import ECRuntimeMOCO.LOTZFirstParetoSharpRuntime

/-!
# M2-B4w — explicit n² first-front runtime bound

Pass A: the Proof102-certified *genuine SEMO* first-Pareto runtime bound
is `V(start) / (1/n)`. The stopped deficit is at most n even if the
initial genotype is already Pareto-optimal. Therefore the actual
unrestricted expected first-front hitting time is at most n². This is the
numerical source-bound form, not an asymptotic gloss on an unnamed drift
certificate. It does not assert the separate full-front Ω(n³) theorem.

Pass B: reuse only the audited M2-B4 drift theorem, the original deficit
and Mathlib's `ENNReal.ofReal_le_ofReal`. HPC candidate, not yet certified.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The actual stopped deficit at every singleton start is at most n. -/
theorem lotzFirstParetoStoppedDeficit_singleton_le_dim {n : Nat}
    (parent : ECRuntime.BitString n) :
    lotzFirstParetoStoppedDeficit
      ({parent} : Finset (ECRuntime.BitString n)) ≤ n := by
  classical
  unfold lotzFirstParetoStoppedDeficit
  split_ifs
  · exact Nat.zero_le _
  · unfold lotzFirstCanonicalDeficit
    exact Nat.sub_le _ _

/-- Unrestricted expected time to reach the first Pareto point under the
actual LOTZ SEMO kernel is bounded above by n², from any singleton. -/
theorem lotzSEMO_firstPareto_runtimeSup_le_n_sq {n : Nat}
    (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFirstParetoTarget ({parent} : Finset _) ≤
        ENNReal.ofReal ((n : Real) ^ 2) := by
  classical
  have hnat := lotzFirstParetoStoppedDeficit_singleton_le_dim parent
  have hreal : lotzFirstParetoStoppedRealDeficit
      ({parent} : Finset (ECRuntime.BitString n)) ≤ (n : Real) := by
    change (lotzFirstParetoStoppedDeficit
      ({parent} : Finset (ECRuntime.BitString n)) : Real) ≤ (n : Real)
    exact_mod_cast hnat
  have hnnonneg : (0 : Real) ≤ n := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hreal hnnonneg
  have hnumeric : ECRuntime.additiveDriftRuntime
      (1 / (n : Real)) lotzFirstParetoStoppedRealDeficit
      ({parent} : Finset (ECRuntime.BitString n)) ≤ (n : Real) ^ 2 := by
    simpa only [ECRuntime.additiveDriftRuntime, one_div, inv_inv,
      pow_two] using hmul
  exact (lotzSEMO_firstPareto_runtimeSup_le_quadratic hn parent).trans
    (ENNReal.ofReal_le_ofReal hnumeric)

end ECRuntimeMOCO
