import ECRuntimeMOCO.OneMinMaxTrueFrontRuntime

/-!
# M3 / Covantes Osuna et al., Stage 568: explicit coarse O(n^3) certificate

The previously proved actual finite-state SEMO runtime bound is made
numeric by bounding the missing-front potential by n+1. This is a genuine
bound for completion of the full OneMinMax Pareto front from ANY valid
initial archive, not the weaker artificial valid-or-complete target. The
paper's sharp Theta(n^2 log n) analysis remains open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- No population can miss more than n+1 Hamming-weight classes. -/
theorem oneMinMaxMissingReal_le_front_size {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxMissingReal population ≤ ((n + 1 : Nat) : Real) := by
  have h : oneMinMaxMissingCount population ≤ n + 1 := by
    unfold oneMinMaxMissingCount
    exact Nat.sub_le _ _
  change ((oneMinMaxMissingCount population : Nat) : Real) ≤
    ((n + 1 : Nat) : Real)
  exact_mod_cast h

/-- An explicit cubic expected-runtime certificate for the genuine
OneMinMax SEMO process with uniform one-bit mutation. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le_cubic {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
      ENNReal.ofReal
        (((n + 1 : Nat) : Real) * (n : Real) *
          ((n + 1 : Nat) : Real)) := by
  have hcertificate := oneMinMaxSEMO_runtimeSup_completeFront_le
    hn start hstart
  have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hscale : (0 : Real) ≤ ((n + 1 : Nat) : Real) * (n : Real) := by positivity
  have hV : oneMinMaxMissingReal start ≤ ((n + 1 : Nat) : Real) :=
    oneMinMaxMissingReal_le_front_size start
  have hnumeric :
      ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        oneMinMaxGuardedPotential start ≤
      ((n + 1 : Nat) : Real) * (n : Real) *
        ((n + 1 : Nat) : Real) := by
    unfold ECRuntime.additiveDriftRuntime
    rw [oneMinMaxGuardedPotential_eq_of_valid start hstart]
    have hinv :
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))⁻¹ =
          ((n + 1 : Nat) : Real) * (n : Real) := by
      rw [inv_div]
      simp
    rw [hinv]
    exact mul_le_mul_of_nonneg_left hV hscale
  exact hcertificate.trans (ENNReal.ofReal_le_ofReal hnumeric)

end ECRuntimeMOCO
