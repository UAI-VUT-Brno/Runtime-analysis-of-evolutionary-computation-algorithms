import ECRuntimeMOCO.OneMinMaxEligibleExpansionLower
import ECRuntimeMOCO.OneMinMaxExactGuardedDrift

/-!
# M3 / Stage 658: actual guarded drift from two-sided eligible parents

The full choice-sum lower bound becomes an explicit state-sensitive drift
lower bound for the *guarded potential used in the global runtime proof*.
It counts distinct parent/bit mutation choices without requiring their
resulting successor archives to be distinct. One-sided contributions
remain for the paper's sharper harmonic analysis.
-/

namespace ECRuntimeMOCO

/-- Two-sided eligible parents yield a direct fraction-of-population lower
bound on the actual OneMinMax SEMO guarded stochastic drift. -/
theorem oneMinMaxGuardedPotential_drift_ge_twoSided_fraction {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population) :
    ((oneMinMaxTwoSidedEligible population).card : Real) /
        (population.card : Real) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxGuardedPotential population := by
  calc
    ((oneMinMaxTwoSidedEligible population).card : Real) /
        (population.card : Real) ≤ oneMinMaxExpansionMass population :=
      oneMinMaxExpansionMass_ge_twoSided_fraction
        population hn hvalid.1
    _ = ECRuntime.driftAt (semoTotalTransition oneMinMax)
          oneMinMaxGuardedPotential population :=
      (oneMinMaxGuardedPotential_drift_eq_expansion
        population hn hvalid).symm

/-- The presence of even one fully eligible parent gives strictly positive
actual drift, with no independence or successor-injectivity assumption. -/
theorem oneMinMaxGuardedPotential_drift_pos_of_twoSided {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population)
    (heligible : (oneMinMaxTwoSidedEligible population).Nonempty) :
    0 < ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedPotential population := by
  have hnum : (0 : Real) <
      ((oneMinMaxTwoSidedEligible population).card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr heligible)
  have hden : (0 : Real) < (population.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hvalid.1)
  exact lt_of_lt_of_le (div_pos hnum hden)
    (oneMinMaxGuardedPotential_drift_ge_twoSided_fraction
      population hn hvalid)

end ECRuntimeMOCO
