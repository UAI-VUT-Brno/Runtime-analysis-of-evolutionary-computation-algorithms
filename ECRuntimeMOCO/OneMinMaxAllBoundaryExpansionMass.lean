import ECRuntimeMOCO.OneMinMaxExactExpansionChoiceFormula
import ECRuntimeMOCO.OneMinMaxBoundaryMultiplicity
import ECRuntimeMOCO.OneMinMaxLowerBoundaryExpansionMass
import ECRuntimeMOCO.OneMinMaxOneSidedExpansionMass

/-!
# M3 / Critical path: aggregate disjoint upper and lower boundary choices

Pass 1 (mathematical): Index the SEMO expansion event by the genuine
uniform parent-coordinate choices, not distinct successor populations.
For a fixed parent and coordinate, upward improvement requires a zero-bit
and an uncovered higher neighboring weight; downward improvement requires
a one-bit and an uncovered lower neighboring weight. The two indicators
are disjoint, so their sum is bounded by the actual success indicator.
Sum this pointwise inequality over all parents and coordinates. The
result incorporates both one-sided and two-sided boundary parents with
no overlap and no independence assumption. This is the missing mass-
aggregation interface for an occupancy-dependent (harmonic) drift bound.

Pass 2 (Lean): Use `oneMinMaxExpansionMass_eq_choice_sum`, `Finset.sum_le_sum`,
and the certified upper/lower all-position expansion lemmas. Retain every
existing source theorem unchanged. Compiler-pending candidate.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The disjoint, legal parent-coordinate mass known to discover a missing
higher or lower OneMinMax objective value, counted *once per mutation choice*.
The two events cannot overlap because a bit is either zero or one. -/
noncomputable def oneMinMaxAllBoundaryChoiceMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real := by
  classical
  exact ∑ parent ∈ population, ∑ i : Fin n,
    ((if ECRuntime.oneCount parent + 1 ∉ representedWeights population ∧
           parent i = false then
        (1 / ((population.card : Real) * (n : Real)) : Real) else 0) +
     (if ECRuntime.oneCount parent - 1 ∉ representedWeights population ∧
           parent i = true then
        (1 / ((population.card : Real) * (n : Real)) : Real) else 0))

/-- Every one-sided and two-sided missing-neighbor choice contributes to
the actual full SEMO expansion event. Unlike separate parentwise estimates,
this bound adds the contributions of *all* boundary parents simultaneously. -/
theorem oneMinMaxExpansionMass_ge_all_boundary_choices {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxAllBoundaryChoiceMass population ≤
      oneMinMaxExpansionMass population := by
  classical
  unfold oneMinMaxAllBoundaryChoiceMass
  rw [oneMinMaxExpansionMass_eq_choice_sum]
  apply Finset.sum_le_sum
  intro parent _hp
  apply Finset.sum_le_sum
  intro i _hi
  by_cases hbit : parent i = true
  · by_cases hlow : ECRuntime.oneCount parent - 1 ∉ representedWeights population
    · have hmem : i ∈ oneMinMaxOnePositions parent := by
        simp [oneMinMaxOnePositions, hbit]
      have hsuccess := oneMinMax_all_one_positions_expand
        population parent hlow i hmem
      simp [hbit, hlow, hsuccess]
    · by_cases hsuccess :
          (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1
      · simp [hbit, hlow, hsuccess]; positivity
      · simp [hbit, hlow, hsuccess]
  · have hfalse : parent i = false := by
      cases hval : parent i with
      | false => rfl
      | true => exact False.elim (hbit hval)
    by_cases hupper : ECRuntime.oneCount parent + 1 ∉ representedWeights population
    · have hmem : i ∈ ECRuntime.zeroPositions parent :=
        (ECRuntime.mem_zeroPositions parent i).2 hfalse
      have hsuccess := oneMinMax_all_zero_positions_expand
        population parent hupper i hmem
      simp [hfalse, hupper, hsuccess]
    · by_cases hsuccess :
          (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1
      · simp [hfalse, hupper, hsuccess]; positivity
      · simp [hfalse, hupper, hsuccess]

end ECRuntimeMOCO
