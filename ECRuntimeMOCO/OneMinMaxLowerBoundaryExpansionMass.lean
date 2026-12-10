import ECRuntimeMOCO.OneMinMaxExactExpansionChoiceFormula
import ECRuntimeMOCO.OneMinMaxBoundaryChoiceMass

/-!
# M3 / Candidate 671: one-sided lower boundary choice mass

Pass 1 (mathematical): in the exact uniform parent-bit choice sum, every
one-bit coordinate of a represented parent with an absent lower neighboring
weight increases the objective-front cardinality. By monotonicity of finite
nonnegative sums, the entire successful-choice mass dominates the lower
boundary contribution k/(n * |P|). This is complementary to Stage 668;
a subsequent disjoint partition is required before any harmonic drift claim.

Pass 2 (Lean): use the existing certified boundary multiplicity,
`oneMinMax_all_one_positions_expand`, and the exact choice-sum identity.
Candidate only; not promoted until external Lean verification.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every one-bit mutation of a represented parent with an uncovered lower
neighbor contributes to actual OneMinMax expansion probability. -/
theorem oneMinMaxExpansionMass_ge_lower_boundary_parent {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hp : parent ∈ population)
    (hlower : ECRuntime.oneCount parent - 1 ∉
      representedWeights population) :
    (ECRuntime.oneCount parent : Real) /
      ((population.card : Real) * (n : Real)) ≤
        oneMinMaxExpansionMass population := by
  classical
  rw [oneMinMaxExpansionMass_eq_choice_sum]
  rw [← oneMinMax_lower_boundary_choice_mass_eq population parent]
  let weight : Real := 1 / ((population.card : Real) * (n : Real))
  have hsubset : oneMinMaxOnePositions parent ⊆
      (Finset.univ : Finset (Fin n)) := by
    intro i _
    exact Finset.mem_univ i
  have hfirst :
      (∑ i ∈ oneMinMaxOnePositions parent, weight) ≤
        ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then weight else 0 := by
    calc
      (∑ i ∈ oneMinMaxOnePositions parent, weight) =
          ∑ i ∈ oneMinMaxOnePositions parent,
            if (representedWeights
              (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
                (representedWeights population).card + 1 then weight else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [if_pos (oneMinMax_all_one_positions_expand
              population parent hlower i hi)]
      _ ≤ ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then weight else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
            intro i _ _
            split
            · dsimp [weight]; positivity
            · exact le_refl 0
  have hsecond :
      (∑ i : Fin n,
        if (representedWeights
          (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
            (representedWeights population).card + 1 then weight else 0) ≤
        ∑ p ∈ population, ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring p i))).card =
              (representedWeights population).card + 1 then weight else 0 := by
    let contribution : ECRuntime.BitString n → Real := fun p =>
      ∑ i : Fin n,
        if (representedWeights
          (semoSelect oneMinMax population (oneBitOffspring p i))).card =
            (representedWeights population).card + 1 then weight else 0
    change contribution parent ≤ ∑ p ∈ population, contribution p
    apply Finset.single_le_sum
    · intro p _
      dsimp [contribution]
      apply Finset.sum_nonneg
      intro i _
      split
      · dsimp [weight]; positivity
      · exact le_refl 0
    · exact hp
  exact le_trans hfirst hsecond

end ECRuntimeMOCO
