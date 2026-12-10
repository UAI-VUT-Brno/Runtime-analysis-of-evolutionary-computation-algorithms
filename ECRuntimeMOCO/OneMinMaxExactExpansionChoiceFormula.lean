import ECRuntimeMOCO.OneMinMaxEligibleParentAggregate
import ECRuntimeMOCO.OneMinMaxExpansionMass

/-!
# M3 / Stage 648: sum the actual successful parent-coordinate choices

The SEMO transition matrix aggregates many distinct parent-coordinate
choices into one successor population. For a harmonic variable-drift
argument one must count choice mass without double-counting an outcome.
Here the total weight of the expansion event is rewritten *exactly* as a
sum over legal uniform choices. The next step is a state-dependent lower
bound on this sum using one-sided as well as two-sided boundary parents.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Exact probability mass of discovering a new OneMinMax weight, expressed
as a sum over *all* legal parent/bit choices of actual SEMO. -/
theorem oneMinMaxExpansionMass_eq_choice_sum {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxExpansionMass population =
      ∑ parent ∈ population, ∑ i : Fin n,
        if (representedWeights
          (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
            (representedWeights population).card + 1 then
          (1 / ((population.card : Real) * (n : Real)) : Real)
        else 0 := by
  classical
  let success : Finset (ECRuntime.BitString n) → Prop :=
    fun next => (representedWeights next).card =
      (representedWeights population).card + 1
  let offspring : ECRuntime.BitString n → Fin n → Finset (ECRuntime.BitString n) :=
    fun parent i => semoSelect oneMinMax population (oneBitOffspring parent i)
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  change (∑ next : Finset (ECRuntime.BitString n),
      if success next then
        ∑ parent ∈ population, ∑ i : Fin n,
          if offspring parent i = next then c else 0
      else 0) =
    ∑ parent ∈ population, ∑ i : Fin n,
      if success (offspring parent i) then c else 0
  calc
    (∑ next : Finset (ECRuntime.BitString n),
      if success next then
        ∑ parent ∈ population, ∑ i : Fin n,
          if offspring parent i = next then c else 0
      else 0) =
      ∑ next : Finset (ECRuntime.BitString n),
        ∑ parent ∈ population, ∑ i : Fin n,
          if success next ∧ offspring parent i = next then c else 0 := by
            apply Finset.sum_congr rfl
            intro next _
            by_cases h : success next <;> simp [h]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
          ∑ next : Finset (ECRuntime.BitString n),
            if success next ∧ offspring parent i = next then c else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro parent _
            rw [Finset.sum_comm]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
          if success (offspring parent i) then c else 0 := by
            apply Finset.sum_congr rfl
            intro parent _
            apply Finset.sum_congr rfl
            intro i _
            have hsingle :
                (∑ next : Finset (ECRuntime.BitString n),
                  if success next ∧ offspring parent i = next then c else 0) =
                    if success (offspring parent i) then c else 0 := by
              calc
                (∑ next : Finset (ECRuntime.BitString n),
                  if success next ∧ offspring parent i = next then c else 0) =
                  ∑ next : Finset (ECRuntime.BitString n),
                    if offspring parent i = next then
                      (if success (offspring parent i) then c else 0) else 0 := by
                      apply Finset.sum_congr rfl
                      intro next _
                      by_cases heq : offspring parent i = next
                      · subst next
                        simp
                      · simp [heq]
                _ = if success (offspring parent i) then c else 0 := by
                  simp

            exact hsingle

end ECRuntimeMOCO
