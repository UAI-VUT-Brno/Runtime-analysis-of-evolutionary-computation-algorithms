import ECRuntimeMOCO.OneMinMaxEligibleGuardedDrift
import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3 / Stage 663: a dimension-only drift floor from two-sided access

The exact number of two-sided eligible parents controls the actual SEMO
stochastic drift. Since weight-unique populations have at most n+1
members, even one such parent supplies a uniform 1/(n+1) bound. This is
not a substitute for counting one-sided gaps in the harmonic analysis.
-/

namespace ECRuntimeMOCO

/-- One fully eligible parent is sufficient for a dimension-only actual
SEMO guarded-drift lower bound; all its bit-coordinate choices are used. -/
theorem oneMinMaxGuardedPotential_drift_ge_inv_succ_of_twoSided {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population)
    (heligible : (oneMinMaxTwoSidedEligible population).Nonempty) :
    1 / (((n + 1 : Nat) : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxGuardedPotential population := by
  have hcard := oneMinMaxWeightUnique_card_le population hvalid.2
  have hnum : (1 : Real) ≤
      ((oneMinMaxTwoSidedEligible population).card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr heligible)
  have hden : (population.card : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hcard
  have hpos : 0 < (population.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hvalid.1)
  have hnpos : (0 : Real) < ((n + 1 : Nat) : Real) := by positivity
  have hratio : 1 / (((n + 1 : Nat) : Real)) ≤
      ((oneMinMaxTwoSidedEligible population).card : Real) /
        (population.card : Real) := by
    apply (div_le_div_iff₀ hnpos hpos).2
    have hscaled : ((n + 1 : Nat) : Real) ≤
        ((oneMinMaxTwoSidedEligible population).card : Real) *
          ((n + 1 : Nat) : Real) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hnum hnpos.le)
    simpa only [one_mul] using le_trans hden hscaled
  exact le_trans hratio
    (oneMinMaxGuardedPotential_drift_ge_twoSided_fraction
      population hn hvalid)

end ECRuntimeMOCO
