import ECRuntimeMOCO.OneMinMaxGuardedStateDrift
import ECRuntimeMOCO.OneMinMaxCardinalityDynamics

/-!
# M3, Stage 598: exact one-step drift/expansion identity

For the real potential counting still-missing OneMinMax weights, every
positive-weight actual SEMO transition decreases the potential by either
zero or exactly one. Thus its stochastic drift is *exactly*, not just
bounded below by, the probability of discovering a new objective value.
This sharpens the interface for a future harmonic/variable-drift analysis;
it is not itself the paper's final expected runtime bound.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- In a valid nonempty population with positive search dimension, the
actual SEMO expected one-step potential decrease equals the total mass
of transitions that discover one new OneMinMax objective weight. -/
theorem oneMinMaxMissingReal_drift_eq_expansion {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population =
    oneMinMaxExpansionMass population := by
  classical
  rw [driftAt_eq_sum_weighted_decrease
    (semoTotalTransition oneMinMax)
    (semoTotalTransition_stochastic oneMinMax)
    oneMinMaxMissingReal population]
  unfold oneMinMaxExpansionMass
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
    have heq : next = population := by
      calc
        next = semoSelect oneMinMax population child := hnext.symm
        _ = population := hreject
    simp [heq]
  · have hinc : (representedWeights next).card =
        (representedWeights population).card + 1 := by
      rw [← hnext]
      exact oneMinMaxPopulation_new_weight_card_step population child hseen
    have hdrop := oneMinMaxMissingReal_drop_one population next hinc
    simp [hinc, hdrop]

end ECRuntimeMOCO
