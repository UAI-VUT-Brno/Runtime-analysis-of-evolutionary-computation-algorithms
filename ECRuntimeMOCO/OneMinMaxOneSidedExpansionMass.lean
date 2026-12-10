import ECRuntimeMOCO.OneMinMaxExactExpansionChoiceFormula
import ECRuntimeMOCO.OneMinMaxBoundaryChoiceMass

/-!
# M3 / Stage 668: one-sided contributions to actual expansion probability

The previous two-sided bound misses every parent with only an upper or
only a lower uncovered neighbor. This result adds the upper one-sided
contribution, counting all zero-bit coordinates, not merely one prescribed
mutation. A symmetric lower-boundary lemma and disjoint aggregate are next.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every zero-bit mutation of an upper-boundary parent expands the actual
OneMinMax objective archive. All those choices contribute their full mass
to the expansion event, even if different choices share a successor. -/
theorem oneMinMaxExpansionMass_ge_upper_boundary_parent {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hp : parent ∈ population)
    (hupper : ECRuntime.oneCount parent + 1 ∉
      representedWeights population) :
    ((n - ECRuntime.oneCount parent : Nat) : Real) /
      ((population.card : Real) * (n : Real)) ≤
        oneMinMaxExpansionMass population := by
  classical
  rw [oneMinMaxExpansionMass_eq_choice_sum]
  rw [← oneMinMax_upper_boundary_choice_mass_eq population parent]
  let weight : Real := 1 / ((population.card : Real) * (n : Real))
  have hzero : ECRuntime.zeroPositions parent ⊆
      (Finset.univ : Finset (Fin n)) := by
    intro i _
    exact Finset.mem_univ i
  have hfirst :
      (∑ i ∈ ECRuntime.zeroPositions parent, weight) ≤
        ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then weight else 0 := by
    calc
      (∑ i ∈ ECRuntime.zeroPositions parent, weight) =
          ∑ i ∈ ECRuntime.zeroPositions parent,
            if (representedWeights
              (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
                (representedWeights population).card + 1 then weight else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [if_pos (oneMinMax_all_zero_positions_expand
              population parent hupper i hi)]
      _ ≤ ∑ i : Fin n,
          if (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 then weight else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hzero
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
