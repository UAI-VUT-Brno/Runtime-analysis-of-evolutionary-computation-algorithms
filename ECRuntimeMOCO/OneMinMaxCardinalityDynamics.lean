import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3, Stage 518: exact SEMO parent-population size dynamics

For OneMinMax, every new objective weight adds exactly one genotype; an
existing weight changes nothing. Together with weight uniqueness, this
bounds the uniform parent-selection denominator by n+1 at every valid step.
The harmonic expected-runtime theorem still requires a stochastic drift or
fitness-level argument for the number of uncovered weights.
-/

namespace ECRuntimeMOCO

/-- Exact genotype count under OneMinMax SEMO environmental selection.
This holds even before proving the weight-uniqueness invariant. -/
theorem oneMinMax_select_card_eq_if {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    (semoSelect oneMinMax population child).card =
      if ECRuntime.oneCount child ∈ representedWeights population then
        population.card else population.card + 1 := by
  classical
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · obtain ⟨parent, hp, hw⟩ := Finset.mem_image.mp hseen
    rw [oneMinMaxPopulation_rejects_existing_weight population child
      ⟨parent, hp, hw⟩]
    simp [hseen]
  · have hnot : child ∉ population := by
      intro hc
      exact hseen (Finset.mem_image.mpr ⟨child, hc, rfl⟩)
    rw [oneMinMaxPopulation_new_weight_eq_insert population child hseen,
      Finset.card_insert_of_notMem hnot]
    simp [hseen]

/-- Weight uniqueness remains valid after one *actual* legal SEMO choice. -/
theorem oneMinMaxWeightUnique_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (hunique : oneMinMaxWeightUnique population) :
    oneMinMaxWeightUnique (oneMinMaxPopulationStep population choice) := by
  exact oneMinMaxWeightUnique_select population
    (oneBitOffspring choice.parent choice.flip_index) hunique

/-- Every weight-unique OneMinMax parent archive, and every resulting
one-generation archive, contains at most n+1 selectable genotypes. -/
theorem oneMinMaxWeightUnique_step_card_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (hunique : oneMinMaxWeightUnique population) :
    (oneMinMaxPopulationStep population choice).card ≤ n + 1 := by
  exact oneMinMaxWeightUnique_card_le
    (oneMinMaxPopulationStep population choice)
    (oneMinMaxWeightUnique_step population choice hunique)

end ECRuntimeMOCO
