import ECRuntimeMOCO.OneMinMaxBidirectionalParentMass

/-!
# M3 / Stage 643: aggregate full-row boundary mutation probability

A single parent with both missing neighbor weights has *all* its n
uniform bit choices improving the objective front. Summing over any
specified eligible collection gives exactly its fraction of the present
population as successful parent-coordinate choice mass. This prepares the
state-dependent population-wide drift needed for variable/harmonic drift;
it does not yet claim the final paper runtime bound.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The actual subset of represented parents for which *both* adjacent
objective levels are unrepresented. -/
noncomputable def oneMinMaxTwoSidedEligible {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    Finset (ECRuntime.BitString n) := by
  classical
  exact population.filter (fun parent =>
    ECRuntime.oneCount parent + 1 ∉ representedWeights population ∧
    ECRuntime.oneCount parent - 1 ∉ representedWeights population)

/-- Every bit mutation from a two-sided eligible parent is an accepted
new OneMinMax objective level under actual SEMO selection. -/
theorem oneMinMax_two_sided_eligible_all_flips_expand {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hparent : parent ∈ oneMinMaxTwoSidedEligible population)
    (i : Fin n) :
    (representedWeights
      (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
        (representedWeights population).card + 1 := by
  classical
  obtain ⟨_, hupper, hlower⟩ :=
    Finset.mem_filter.mp (show parent ∈ population.filter (fun p =>
      ECRuntime.oneCount p + 1 ∉ representedWeights population ∧
      ECRuntime.oneCount p - 1 ∉ representedWeights population) from hparent)
  exact oneMinMax_bidirectional_parent_all_flips_expand
    population parent hupper hlower i

/-- The probability mass of *all* parent-coordinate pairs with a parent
in the specified eligible subset is exactly `|eligible| / |population|`.
The formula counts choices, not distinct resulting successor archives. -/
theorem oneMinMax_two_sided_eligible_choice_mass {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty) :
    (∑ parent ∈ oneMinMaxTwoSidedEligible population,
      ((∑ _i ∈ ECRuntime.zeroPositions parent,
        (1 / ((population.card : Real) * (n : Real)) : Real)) +
      (∑ _i ∈ oneMinMaxOnePositions parent,
        (1 / ((population.card : Real) * (n : Real)) : Real)))) =
      (oneMinMaxTwoSidedEligible population).card / (population.card : Real) := by
  classical
  calc
    (∑ parent ∈ oneMinMaxTwoSidedEligible population,
      ((∑ _i ∈ ECRuntime.zeroPositions parent,
        (1 / ((population.card : Real) * (n : Real)) : Real)) +
      (∑ _i ∈ oneMinMaxOnePositions parent,
        (1 / ((population.card : Real) * (n : Real)) : Real)))) =
        ∑ _parent ∈ oneMinMaxTwoSidedEligible population,
          (1 / (population.card : Real)) := by
            apply Finset.sum_congr rfl
            intro parent _
            exact oneMinMax_bidirectional_parent_mass_eq_inv_card
              population parent hn hpop
    _ = (oneMinMaxTwoSidedEligible population).card / (population.card : Real) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

end ECRuntimeMOCO
