import ECRuntimeMOCO.OneMinMaxOneBitNeighbors

/-!
# M3: guaranteed accessibility of the next OneMinMax weight

For a nonmaximal Hamming weight, a zero coordinate exists and flipping that
coordinate has the prescribed upward effect. This is a deterministic
existence statement: the probability of selecting the right parent/index
under uniform SEMO is the remaining runtime-analysis obligation.
-/

namespace ECRuntimeMOCO

/-- A binary string with fewer than `n` one-bits contains a zero bit. -/
theorem exists_zero_coordinate_of_oneCount_lt {n : Nat}
    (x : ECRuntime.BitString n)
    (hlt : ECRuntime.oneCount x < n) :
    ∃ i : Fin n, x i = false := by
  classical
  by_contra hnone
  have hall : x = ECRuntime.allOnes n := by
    funext i
    cases hi : x i with
    | false => exact False.elim (hnone ⟨i, hi⟩)
    | true => simp [ECRuntime.allOnes]
  have hmax : ECRuntime.oneCount x = n := by simp [hall]
  omega

/-- Every nonmaximal OneMinMax weight has an accessible upper neighbor under
one-bit mutation. This is before uniform-parent probability accounting. -/
theorem exists_oneBit_upper_neighbor {n : Nat}
    (x : ECRuntime.BitString n)
    (hlt : ECRuntime.oneCount x < n) :
    ∃ i : Fin n,
      ECRuntime.oneCount (oneBitOffspring x i) =
        ECRuntime.oneCount x + 1 := by
  obtain ⟨i, hi⟩ := exists_zero_coordinate_of_oneCount_lt x hlt
  refine ⟨i, ?_⟩
  simpa [oneBitOffspring] using
    ECRuntime.oneCount_mutate_single_of_false x i hi

/-- If that adjacent weight is still missing from the OneMinMax archive,
choosing the parent and correct bit increases archive coverage exactly by one. -/
theorem oneMinMax_step_card_succ_of_fresh_upper_neighbor {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (hfalse : choice.parent choice.flip_index = false)
    (hnew : ECRuntime.oneCount choice.parent + 1 ∉
      representedWeights population) :
    (representedWeights
      (oneMinMaxPopulationStep population choice)).card =
        (representedWeights population).card + 1 := by
  have hweight : ECRuntime.oneCount
      (oneBitOffspring choice.parent choice.flip_index) =
        ECRuntime.oneCount choice.parent + 1 := by
    simpa [oneBitOffspring] using
      ECRuntime.oneCount_mutate_single_of_false choice.parent
        choice.flip_index hfalse
  simpa [oneMinMaxPopulationStep, semoStep, hweight] using
    oneMinMaxPopulation_new_weight_card_step population
      (oneBitOffspring choice.parent choice.flip_index)
      (by simpa [hweight] using hnew)

end ECRuntimeMOCO
