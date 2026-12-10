import ECRuntimeMOCO.OneMinMaxExplicitCubicRuntime

/-!
# M3 / Covantes Osuna et al., Stage 573: actual initial-deficit runtime

Replace the worst-case `n+1` envelope in the coarse actual-SEMO runtime
certificate with the *exact initial number of uncovered front levels*.
This is a strictly sharper bound whenever the starting population
already covers any objective weight and also makes the zero-runtime
case of a complete valid front explicit.  It is not the paper's tight
harmonic runtime theorem.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The expected number of SEMO iterations until all `n+1` OneMinMax
weights have appeared is at most `n(n+1)` times the number of levels
missing at initialization, for every valid starting archive. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le_initial_deficit {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
      ENNReal.ofReal
        (((n + 1 : Nat) : Real) * (n : Real) *
          (oneMinMaxMissingCount start : Real)) := by
  have hcertificate := oneMinMaxSEMO_runtimeSup_completeFront_le
    hn start hstart
  have hinv :
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))⁻¹ =
        ((n + 1 : Nat) : Real) * (n : Real) := by
    rw [inv_div]
    simp
  have hnumeric :
      ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        oneMinMaxGuardedPotential start =
      ((n + 1 : Nat) : Real) * (n : Real) *
        (oneMinMaxMissingCount start : Real) := by
    unfold ECRuntime.additiveDriftRuntime
    rw [oneMinMaxGuardedPotential_eq_of_valid start hstart, hinv]
    rfl
  rw [hnumeric] at hcertificate
  exact hcertificate

end ECRuntimeMOCO
