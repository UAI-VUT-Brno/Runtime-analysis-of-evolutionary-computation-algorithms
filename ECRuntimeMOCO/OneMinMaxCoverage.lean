import ECRuntimeMOCO.CovantesOsunaEtAl2020Proofs

/-!
# M3: combinatorial bounds for OneMinMax front coverage

These facts turn the already certified exact weight-set insertion theorem
into a finite potential with a hard upper bound of n+1 represented values.
They do not yet calculate the probability of discovering each new weight.
-/

namespace ECRuntimeMOCO

/-- Every represented OneMinMax Hamming weight is between zero and n. -/
theorem representedWeights_subset_range {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    representedWeights population ⊆ Finset.range (n + 1) := by
  classical
  intro k hk
  obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr
    (Nat.lt_succ_of_le (ECRuntime.oneCount_le x))

/-- At most n+1 distinct objective vectors can be represented by OneMinMax. -/
theorem representedWeights_card_le {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    (representedWeights population).card ≤ n + 1 := by
  have h := Finset.card_le_card (representedWeights_subset_range population)
  simpa using h

/-- With an unseen objective weight, the number of represented OneMinMax
values increases by exactly one; no other weight is deleted. -/
theorem oneMinMaxPopulation_new_weight_card_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hnew : ECRuntime.oneCount child ∉ representedWeights population) :
    (representedWeights (semoSelect oneMinMax population child)).card =
      (representedWeights population).card + 1 := by
  rw [oneMinMaxPopulation_weights_step]
  simp [hnew]

/-- Every OneMinMax step weakly increases the number of distinct weights. -/
theorem oneMinMaxPopulation_weights_card_monotone {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    (representedWeights population).card ≤
      (representedWeights (semoSelect oneMinMax population child)).card := by
  exact Finset.card_le_card
    (oneMinMaxPopulation_weights_monotone population child)

end ECRuntimeMOCO
