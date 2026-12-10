import ECRuntimeMOCO.OneMinMaxStateDependentDrift
import ECRuntimeMOCO.OneMinMaxGuardedRuntime

/-!
# M3 / Covantes Osuna et al. (2020), Stage 593

The preceding state-dependent expansion bound applies to the real missing-
weight observable. Here it is transferred to the *guarded potential* already
used by the certified expected-runtime argument, using the actual SEMO
positive-weight successor invariant. This is the missing local interface
for a future variable-drift/harmonic argument; it does not itself establish
the paper's tight runtime bound.
-/

namespace ECRuntimeMOCO

/-- On every valid, incomplete population the guarded drift retains the
current actual parent cardinality rather than its worst-case n+1 bound. -/
theorem oneMinMaxGuardedPotential_drift_ge_current_card {n : Nat}
    (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ oneMinMaxResolvedOrInvalid) :
    1 / ((population.card : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxGuardedPotential population := by
  classical
  have hvalid : oneMinMaxValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population := by
    by_contra hnone
    push Not at hnone
    have hzero := (oneMinMaxMissingCount_eq_zero_iff population).2 hnone
    exact houtside (Or.inr hzero)
  rw [oneMinMaxGuardedPotential_drift_eq_of_valid population hn hvalid]
  exact oneMinMaxMissingReal_drift_ge_current_population_card
    population hn hvalid.1 hmissing

end ECRuntimeMOCO
