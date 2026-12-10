import ECRuntimeMOCO.OneMinMaxCardinalityDynamics

/-! M3 Stage 523: explicit parent denominators for SEMO. -/
namespace ECRuntimeMOCO
/-- Every one-step successor of a weight-unique population obeys the
uniform SEMO population cap. -/
theorem oneMinMax_successor_card_bound {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (hunique : oneMinMaxWeightUnique population) :
    (oneMinMaxPopulationStep population choice).card ≤ n + 1 := by
  exact oneMinMaxWeightUnique_step_card_le population choice hunique
end ECRuntimeMOCO
