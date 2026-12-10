import ECRuntimeMOCO.OneMinMaxHarmonicSelectionStep
import ECRuntimeMOCO.OneMinMaxExactExpansionDrift

/-!
# M3 / Proof 60: actual stochastic harmonic missing-level drift

Pass A. Let m>0 denote the number of missing OneMinMax objective levels.
On every positive-probability transition of the genuine uniform-parent,
one-bit SEMO kernel, either the archive does not change (represented child
weight), or exactly one fresh objective level is accepted. In the latter
case the certified harmonic selection identity gives a potential decrease
H_m-H_(m-1)=1/m. Therefore the true finite stochastic drift in H_m is
exactly Pr[expansion]/m. This is not a change to the algorithm and does
not assume independent discovery events or uniform occupancy.

Pass B. Reuse the certified exact choice-to-transition bridge,
OneMinMaxHarmonicSelectionStep and ECRuntime's stochastic drift identity.
This candidate intentionally does not import the still-unverified hazard.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Actual SEMO harmonic drift equals its true (all-parent, all-coordinate)
front expansion probability divided by the number of missing objective
levels. No proxy selection process or hazard assumptions. -/
theorem oneMinMaxHarmonicMissing_drift_eq_expansion_div {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n)
    (_hmissing : 0 < oneMinMaxMissingCount population) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        ECRuntime.harmonicReal (oneMinMaxMissingCount next)) population =
    oneMinMaxExpansionMass population /
      (oneMinMaxMissingCount population : Real) := by
  classical
  rw [driftAt_eq_sum_weighted_decrease
    (semoTotalTransition oneMinMax)
    (semoTotalTransition_stochastic oneMinMax)
    (fun next : Finset (ECRuntime.BitString n) =>
      ECRuntime.harmonicReal (oneMinMaxMissingCount next)) population]
  unfold oneMinMaxExpansionMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro next _
  rw [semoTotalTransition_valid_row oneMinMax population next hpop hn]
  by_cases hz : semoTransitionWeight oneMinMax population next = 0
  · simp [hz]
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hz
  let child : ECRuntime.BitString n := oneBitOffspring parent index
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · obtain ⟨old, hold, heqweight⟩ := Finset.mem_image.mp hseen
    have hreject : semoSelect oneMinMax population child = population :=
      oneMinMaxPopulation_rejects_existing_weight population child
        ⟨old, hold, heqweight⟩
    have heq : next = population := hnext.symm.trans hreject
    simp [heq]
  · have hcard : (representedWeights next).card =
        (representedWeights population).card + 1 := by
      rw [← hnext]
      exact oneMinMaxPopulation_new_weight_card_step population child hseen
    have hdrop :
        ECRuntime.harmonicReal (oneMinMaxMissingCount population) -
          ECRuntime.harmonicReal (oneMinMaxMissingCount next) =
        (1 : Real) / (oneMinMaxMissingCount population : Real) := by
      rw [← hnext]
      exact oneMinMax_harmonic_drop_fresh population child hseen
    simp only [if_pos hcard, hdrop]
    simp [div_eq_mul_inv]

end ECRuntimeMOCO
