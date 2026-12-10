import ECRuntimeMOCO.OneMinMaxGlobalProgress

/-!
# M3 / E4, Stage 538: natural-valued remaining-front potential

An actual OneMinMax SEMO step never increases the number of uncovered
objective weights. The number drops *exactly* by one if a new weight is
accepted. Combining this with Stage 533's uniform expansion floor is the
next step towards a finite-state additive-drift runtime certificate.
-/

namespace ECRuntimeMOCO

/-- Number of unrepresented OneMinMax objective vectors among 0,...,n. -/
noncomputable def oneMinMaxMissingCount {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Nat :=
  (n + 1) - (representedWeights population).card

/-- A valid SEMO environmental-selection step never increases the
number of missing weights. This holds even without weight uniqueness. -/
theorem oneMinMaxMissingCount_select_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    oneMinMaxMissingCount (semoSelect oneMinMax population child) ≤
      oneMinMaxMissingCount population := by
  unfold oneMinMaxMissingCount
  have hmono := oneMinMaxPopulation_weights_card_monotone population child
  omega

/-- Discovering a fresh objective weight reduces the number of missing
weights by *exactly one*. -/
theorem oneMinMaxMissingCount_select_fresh {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hnew : ECRuntime.oneCount child ∉ representedWeights population) :
    oneMinMaxMissingCount (semoSelect oneMinMax population child) + 1 =
      oneMinMaxMissingCount population := by
  unfold oneMinMaxMissingCount
  have hcard := oneMinMaxPopulation_new_weight_card_step
    population child hnew
  have hbound := representedWeights_card_le
    (semoSelect oneMinMax population child)
  omega

/-- The potential is zero exactly when every OneMinMax weight is covered. -/
theorem oneMinMaxMissingCount_eq_zero_iff {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxMissingCount population = 0 ↔
      ∀ j : Nat, j ≤ n → j ∈ representedWeights population := by
  classical
  have hsub := representedWeights_subset_range population
  have hbound := representedWeights_card_le population
  constructor
  · intro hz
    have hcard : (representedWeights population).card = n + 1 := by
      unfold oneMinMaxMissingCount at hz
      omega
    have heq : representedWeights population = Finset.range (n + 1) := by
      apply Finset.eq_of_subset_of_card_le hsub
      simpa using hcard.ge
    intro j hj
    rw [heq]
    exact Finset.mem_range.mpr (by omega)
  · intro hall
    have heq : representedWeights population = Finset.range (n + 1) := by
      apply Finset.Subset.antisymm hsub
      intro j hj
      exact hall j (by exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    unfold oneMinMaxMissingCount
    simp [heq]

end ECRuntimeMOCO
