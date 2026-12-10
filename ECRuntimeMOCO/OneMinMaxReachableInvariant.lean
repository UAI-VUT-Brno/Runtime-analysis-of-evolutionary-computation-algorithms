import ECRuntimeMOCO.OneMinMaxConcreteDrift
import ECRuntimeMOCO.OneMinMaxCardinalityDynamics
import ECRuntimeMOCO.SEMONonemptySupport

/-!
# M3 / Stage 553: reachable-state invariant for the genuine SEMO matrix

The preceding drift theorem applies to nonempty, weight-unique states.
We now prove that every positive-probability successor of such a state
has these same properties.  The result is the missing support-invariance
hypothesis required to restrict the generic additive-drift analysis to
actual OneMinMax SEMO trajectories.  No artificial assumption about
independent offspring or selection is introduced.
-/

namespace ECRuntimeMOCO

/-- Every positive-mass transition of the complete SEMO stochastic
matrix from a valid archive leads to a valid archive. -/
theorem oneMinMax_valid_successor_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population)
    (hweight : semoTotalTransition oneMinMax population next ≠ 0) :
    next.Nonempty ∧ oneMinMaxWeightUnique next := by
  classical
  have hraw : semoTransitionWeight oneMinMax population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row oneMinMax population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hraw
  rw [← hnext]
  exact ⟨semoSelect_nonempty oneMinMax population
      (oneBitOffspring parent index) hpop,
    oneMinMaxWeightUnique_select population
      (oneBitOffspring parent index) hunique⟩

/-- Consequently, the stochastic matrix puts zero mass on every invalid
successor from a valid OneMinMax archive. -/
theorem oneMinMax_invalid_successor_mass_zero {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population)
    (hbad : ¬ (next.Nonempty ∧ oneMinMaxWeightUnique next)) :
    semoTotalTransition oneMinMax population next = 0 := by
  by_contra hnonzero
  exact hbad (oneMinMax_valid_successor_of_positive_weight
    population next hn hpop hunique hnonzero)

end ECRuntimeMOCO
