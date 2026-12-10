import ECRuntimeMOCO.OneMinMaxExactExpansionDrift

/-!
# M3, Stage 603: exact guarded SEMO expansion drift

The real missing-weight drift of actual OneMinMax SEMO equals the complete
new-objective-weight discovery probability. Existing verified invariance
shows that the same equality holds for the guarded potential used by the
full runtime theorem, on every valid state. This removes any slack from
the local drift-to-expansion step; the tight harmonic global runtime
argument remains open.
-/

namespace ECRuntimeMOCO

/-- On every valid nonempty OneMinMax SEMO state with positive dimension,
the *guarded* stochastic drift is exactly the full probability mass of
accepted offspring with a new objective value. -/
theorem oneMinMaxGuardedPotential_drift_eq_expansion {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedPotential population =
        oneMinMaxExpansionMass population := by
  rw [oneMinMaxGuardedPotential_drift_eq_of_valid population hn hvalid]
  exact oneMinMaxMissingReal_drift_eq_expansion population hvalid.1 hn

end ECRuntimeMOCO
