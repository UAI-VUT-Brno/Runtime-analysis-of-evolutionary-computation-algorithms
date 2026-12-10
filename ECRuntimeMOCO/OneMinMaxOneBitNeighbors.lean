import ECRuntimeMOCO.OneMinMaxCoverage

/-!
# M3: local movement in the OneMinMax Pareto front

One-bit variation changes Hamming weight by exactly one. Combining this
with the verified weight-set update characterizes the only possible new
OneMinMax objective vector in a SEMO step. This is the deterministic input
to the pending harmonic waiting-time analysis.
-/

namespace ECRuntimeMOCO

/-- One-bit mutation changes Hamming weight by precisely plus or minus one. -/
theorem oneCount_oneBitOffspring_neighbor {n : Nat}
    (x : ECRuntime.BitString n) (i : Fin n) :
    ECRuntime.oneCount (oneBitOffspring x i) = ECRuntime.oneCount x + 1 ∨
      ECRuntime.oneCount (oneBitOffspring x i) + 1 = ECRuntime.oneCount x := by
  cases hi : x i with
  | false =>
      left
      simpa [oneBitOffspring] using
        ECRuntime.oneCount_mutate_single_of_false x i hi
  | true =>
      right
      simpa [oneBitOffspring] using
        ECRuntime.oneCount_mutate_single_of_true x i hi

/-- A legal SEMO step represents exactly the old OneMinMax weights plus the
weight of the selected one-bit offspring, even when the child is rejected. -/
theorem oneMinMax_step_representedWeights {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) :
    representedWeights (oneMinMaxPopulationStep population choice) =
      insert (ECRuntime.oneCount
        (oneBitOffspring choice.parent choice.flip_index))
        (representedWeights population) := by
  simpa [oneMinMaxPopulationStep, semoStep] using
    oneMinMaxPopulation_weights_step population
      (oneBitOffspring choice.parent choice.flip_index)

/-- Every new weight discovered by a SEMO step is adjacent to the weight of
some already represented parent. -/
theorem oneMinMax_new_weight_adjacent {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) :
    ∃ oldWeight ∈ representedWeights population,
      ECRuntime.oneCount
          (oneBitOffspring choice.parent choice.flip_index) = oldWeight + 1 ∨
        ECRuntime.oneCount
          (oneBitOffspring choice.parent choice.flip_index) + 1 = oldWeight := by
  refine ⟨ECRuntime.oneCount choice.parent, ?_, ?_⟩
  · exact Finset.mem_image.mpr
      ⟨choice.parent, choice.parent_mem, rfl⟩
  · exact oneCount_oneBitOffspring_neighbor choice.parent choice.flip_index

/-- A single SEMO generation adds at most one represented OneMinMax weight. -/
theorem oneMinMax_step_card_le_succ {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) :
    (representedWeights (oneMinMaxPopulationStep population choice)).card ≤
      (representedWeights population).card + 1 := by
  rw [oneMinMax_step_representedWeights]
  by_cases h : ECRuntime.oneCount
      (oneBitOffspring choice.parent choice.flip_index) ∈
        representedWeights population
  · simp [h]
  · simp [h]

end ECRuntimeMOCO
