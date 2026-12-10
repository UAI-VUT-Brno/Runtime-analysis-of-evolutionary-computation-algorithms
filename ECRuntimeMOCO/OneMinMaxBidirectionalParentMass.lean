import ECRuntimeMOCO.OneMinMaxAllBoundaryChoiceMass

/-!
# M3 / Stage 638: cancellation of the full two-sided boundary mass

At a represented OneMinMax weight with both neighboring weights missing,
every flip coordinate expands the objective front.  The exact combined
choice mass, with a fixed parent, simplifies to `1 / |P|` in positive
dimension.  This is the mass of choosing *that parent*; one must still
account for the set of eligible parents before inferring a sharp global
fitness-level or harmonic runtime estimate.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- In positive dimension and a nonempty population, the mass of all
upward and downward coordinate choices for a fixed parent is exactly the
uniform parent-choice probability. -/
theorem oneMinMax_bidirectional_parent_mass_eq_inv_card {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hn : 0 < n) (hpop : population.Nonempty) :
    (∑ _i ∈ ECRuntime.zeroPositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) +
    (∑ _i ∈ oneMinMaxOnePositions parent,
      (1 / ((population.card : Real) * (n : Real)) : Real)) =
    1 / (population.card : Real) := by
  rw [oneMinMax_all_boundary_choice_mass_eq]
  have hn0 : (n : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hc0 : (population.card : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hpop))
  field_simp [hn0, hc0]

/-- If both neighbor objective levels are unrepresented, every bit flip
of the specified parent is a strict coverage improvement.  Together with
the preceding mass identity this identifies an entire parent-choice row of
successful mutation choices, not merely a single successful coordinate. -/
theorem oneMinMax_bidirectional_parent_all_flips_expand {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hupper : ECRuntime.oneCount parent + 1 ∉
      representedWeights population)
    (hlower : ECRuntime.oneCount parent - 1 ∉
      representedWeights population) :
    ∀ i : Fin n,
      (representedWeights
        (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
        (representedWeights population).card + 1 := by
  intro i
  exact oneMinMax_all_bits_expand_if_both_neighbors_missing
    population parent hupper hlower i

end ECRuntimeMOCO
