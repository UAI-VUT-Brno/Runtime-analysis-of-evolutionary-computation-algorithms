import ECRuntimeMOCO.OneMinMaxBoundaryAccess

/-!
# M3, Stage 493: lower OneMinMax boundary exploration

The earlier module proves accessibility of an unseen higher Hamming weight.
This module supplies the dual lower-weight step with precisely the existing
one-bit mutation semantics and exact archive insertion formula. Neither
statement silently assumes a particular parent-selection probability.
-/

namespace ECRuntimeMOCO

/-- A nonzero Hamming weight implies the existence of a true bit. -/
theorem exists_true_coordinate_of_oneCount_pos {n : Nat}
    (x : ECRuntime.BitString n)
    (hpos : 0 < ECRuntime.oneCount x) :
    ∃ i : Fin n, x i = true := by
  classical
  by_contra hnone
  have hall : x = ECRuntime.allZeros n := by
    funext i
    cases hi : x i with
    | false => simp [ECRuntime.allZeros]
    | true => exact False.elim (hnone ⟨i, hi⟩)
  have hzero : ECRuntime.oneCount x = 0 := by simp [hall]
  omega

/-- Every positive OneMinMax weight has an accessible lower neighbor. -/
theorem exists_oneBit_lower_neighbor {n : Nat}
    (x : ECRuntime.BitString n)
    (hpos : 0 < ECRuntime.oneCount x) :
    ∃ i : Fin n,
      ECRuntime.oneCount (oneBitOffspring x i) + 1 =
        ECRuntime.oneCount x := by
  obtain ⟨i, hi⟩ := exists_true_coordinate_of_oneCount_pos x hpos
  refine ⟨i, ?_⟩
  simpa [oneBitOffspring] using
    ECRuntime.oneCount_mutate_single_of_true x i hi

/-- A fresh lower neighbor increases the set of represented weights by
exactly one. The change happens for the chosen parent/index, not every step. -/
theorem oneMinMax_step_card_succ_of_fresh_lower_neighbor {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (htrue : choice.parent choice.flip_index = true)
    (hnew : ECRuntime.oneCount choice.parent - 1 ∉
      representedWeights population) :
    (representedWeights
      (oneMinMaxPopulationStep population choice)).card =
        (representedWeights population).card + 1 := by
  have hstep : ECRuntime.oneCount
      (oneBitOffspring choice.parent choice.flip_index) + 1 =
        ECRuntime.oneCount choice.parent := by
    simpa [oneBitOffspring] using
      ECRuntime.oneCount_mutate_single_of_true choice.parent
        choice.flip_index htrue
  have hweight : ECRuntime.oneCount
      (oneBitOffspring choice.parent choice.flip_index) =
        ECRuntime.oneCount choice.parent - 1 := by omega
  have hfresh : ECRuntime.oneCount
      (oneBitOffspring choice.parent choice.flip_index) ∉
        representedWeights population := by
    rw [hweight]
    exact hnew
  simpa [oneMinMaxPopulationStep, semoStep] using
    oneMinMaxPopulation_new_weight_card_step population
      (oneBitOffspring choice.parent choice.flip_index) hfresh

end ECRuntimeMOCO
