import ECRuntimeMOCO.OneMinMaxBoundaryMultiplicity
import ECRuntimeMOCO.SEMOUniformKernelNormalization

/-!
# M3 / Stage 628: full coordinate mass of boundary discoveries

The certified boundary multiplicities from Stage 623 quantify the number
of successful mutation coordinates. Here those cardinalities are converted
into the exact uniform parent/coordinate *choice mass*; no independence or
assumption that distinct mutations yield distinct selected archives is used.
The next mathematical step is to relate this disjoint choice mass to the
actual expansion event summed over successor populations, enabling a
harmonic-style variable-drift bound.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Uniform one-parent, one-coordinate choice mass over all zero-bit
coordinates of a fixed parent is exactly `(n - weight)/(n * |P|)`. -/
theorem oneMinMax_upper_boundary_choice_mass_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) :
    (∑ _i ∈ ECRuntime.zeroPositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
    ((n - ECRuntime.oneCount parent : Nat) : Real) /
      ((population.card : Real) * (n : Real)) := by
  calc
    (∑ _i ∈ ECRuntime.zeroPositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
        ((ECRuntime.zeroPositions parent).card : Real) *
          (1 / ((population.card : Real) * (n : Real))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((n - ECRuntime.oneCount parent : Nat) : Real) /
        ((population.card : Real) * (n : Real)) := by
      rw [oneMinMax_upper_successful_index_count]
      ring

/-- Exactly `weight/(n * |P|)` of the uniform parent/coordinate choice
mass corresponds to the one-bit positions of this fixed parent. -/
theorem oneMinMax_lower_boundary_choice_mass_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) :
    (∑ _i ∈ oneMinMaxOnePositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
    (ECRuntime.oneCount parent : Real) /
      ((population.card : Real) * (n : Real)) := by
  calc
    (∑ _i ∈ oneMinMaxOnePositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
        ((oneMinMaxOnePositions parent).card : Real) *
          (1 / ((population.card : Real) * (n : Real))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (ECRuntime.oneCount parent : Real) /
        ((population.card : Real) * (n : Real)) := by
      rw [oneMinMax_lower_successful_index_count]
      ring

/-- Every coordinate counted in the upper boundary choice mass gives a
strict one-objective-level expansion when the next level is missing. -/
theorem oneMinMax_upper_boundary_all_choices_successful {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hmissing : ECRuntime.oneCount parent + 1 ∉
      representedWeights population) :
    ∀ i ∈ ECRuntime.zeroPositions parent,
      (representedWeights
        (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
          (representedWeights population).card + 1 := by
  intro i hi
  exact oneMinMax_all_zero_positions_expand
    population parent hmissing i hi

/-- The lower boundary has the analogous strict expansion property. -/
theorem oneMinMax_lower_boundary_all_choices_successful {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hmissing : ECRuntime.oneCount parent - 1 ∉
      representedWeights population) :
    ∀ i ∈ oneMinMaxOnePositions parent,
      (representedWeights
        (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
          (representedWeights population).card + 1 := by
  intro i hi
  exact oneMinMax_all_one_positions_expand
    population parent hmissing i hi

end ECRuntimeMOCO
