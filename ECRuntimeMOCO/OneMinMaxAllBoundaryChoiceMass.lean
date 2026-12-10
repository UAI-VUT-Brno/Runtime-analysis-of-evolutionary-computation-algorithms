import ECRuntimeMOCO.OneMinMaxBoundaryChoiceMass

/-!
# M3 / Stage 633: aggregate mass of both mutation directions

All `n` coordinates of a fixed parent partition into zero-bit upward and
one-bit downward mutations. When both neighboring weights are undiscovered,
all these choices cause a strict objective-level expansion. This supports
future state-dependent probability and harmonic-runtime arguments; it does
not yet sum over multiple selectable parents or establish a hitting bound.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The two successful-coordinate masses sum to the entire parent-specific
coordinate-choice mass `n / (n * |P|)`. The formula holds with zero
denominators as well; no cancellation by `n` or `|P|` is used. -/
theorem oneMinMax_all_boundary_choice_mass_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) :
    (∑ _i ∈ ECRuntime.zeroPositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) +
    (∑ _i ∈ oneMinMaxOnePositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
    (n : Real) / ((population.card : Real) * (n : Real)) := by
  rw [oneMinMax_upper_boundary_choice_mass_eq,
      oneMinMax_lower_boundary_choice_mass_eq]
  rw [← add_div]
  have hle : ECRuntime.oneCount parent ≤ n :=
    ECRuntime.oneCount_le parent
  have hsum : (n - ECRuntime.oneCount parent) +
      ECRuntime.oneCount parent = n := Nat.sub_add_cancel hle
  exact congrArg (fun k : Real =>
    k / ((population.card : Real) * (n : Real)))
    (by exact_mod_cast hsum)

/-- Every coordinate causes a new represented objective level if both
adjacent levels of the parent are absent. This is a precise property of
actual SEMO environmental selection, not a hypothetical coupon process. -/
theorem oneMinMax_all_bits_expand_if_both_neighbors_missing {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hupper : ECRuntime.oneCount parent + 1 ∉
      representedWeights population)
    (hlower : ECRuntime.oneCount parent - 1 ∉
      representedWeights population)
    (i : Fin n) :
    (representedWeights
      (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
        (representedWeights population).card + 1 := by
  cases hi : parent i with
  | false =>
      apply oneMinMax_all_zero_positions_expand
        population parent hupper i
      exact (ECRuntime.mem_zeroPositions parent i).mpr hi
  | true =>
      apply oneMinMax_all_one_positions_expand
        population parent hlower i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

end ECRuntimeMOCO
