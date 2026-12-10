import ECRuntimeMOCO.OneMinMaxExactExpansionChoiceFormula

/-!
# M3 / Stage 653: aggregate actual expansion probability of eligible parents

Round 37 certified an exact choice-sum formula for the full actual SEMO
expansion probability. This stage retains every parent whose upward and
downward neighboring OneMinMax weights are both missing, then lower-bounds
the full probability by their entire choice mass. Distinct parent/bit
choices that lead to the same next archive are counted in the original
choice distribution; no unjustified injectivity is assumed.
The one-sided boundary contributions needed for tight harmonic drift remain.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every fully eligible parent contributes all its mutation coordinates
to the actual probability of a strict objective-front expansion. -/
theorem oneMinMaxExpansionMass_ge_twoSided_choice_sum {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    (∑ _parent ∈ oneMinMaxTwoSidedEligible population,
      ∑ _i : Fin n,
        (1 / ((population.card : Real) * (n : Real)) : Real)) ≤
      oneMinMaxExpansionMass population := by
  classical
  rw [oneMinMaxExpansionMass_eq_choice_sum]
  have hsubset : oneMinMaxTwoSidedEligible population ⊆ population := by
    intro parent hmem
    exact (Finset.mem_filter.mp (show parent ∈ population.filter
      (fun x => ECRuntime.oneCount x + 1 ∉ representedWeights population ∧
        ECRuntime.oneCount x - 1 ∉ representedWeights population)
      from hmem)).1
  calc
    (∑ parent ∈ oneMinMaxTwoSidedEligible population,
      ∑ _i : Fin n, (1 / ((population.card : Real) * (n : Real)) : Real)) =
      ∑ parent ∈ oneMinMaxTwoSidedEligible population,
        ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then
            (1 / ((population.card : Real) * (n : Real)) : Real)
          else 0 := by
            apply Finset.sum_congr rfl
            intro parent hp
            apply Finset.sum_congr rfl
            intro i _
            rw [if_pos (oneMinMax_two_sided_eligible_all_flips_expand
              population parent hp i)]
    _ ≤ ∑ parent ∈ population,
        ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then
            (1 / ((population.card : Real) * (n : Real)) : Real)
          else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
            intro parent _ _
            apply Finset.sum_nonneg
            intro i _
            split
            · positivity
            · exact le_refl 0

/-- At positive dimension, the two-sided eligible-parent contribution
simplifies to their fraction of the current SEMO population. -/
theorem oneMinMaxExpansionMass_ge_twoSided_fraction {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty) :
    ((oneMinMaxTwoSidedEligible population).card : Real) /
      (population.card : Real) ≤ oneMinMaxExpansionMass population := by
  have hn0 : (n : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hc0 : (population.card : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hpop))
  have hsum :
      (∑ parent ∈ oneMinMaxTwoSidedEligible population,
        ∑ _i : Fin n,
          (1 / ((population.card : Real) * (n : Real)) : Real)) =
        ((oneMinMaxTwoSidedEligible population).card : Real) /
          (population.card : Real) := by
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hn0, hc0]
  rw [← hsum]
  exact oneMinMaxExpansionMass_ge_twoSided_choice_sum population

end ECRuntimeMOCO
