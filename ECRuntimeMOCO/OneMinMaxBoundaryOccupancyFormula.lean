import ECRuntimeMOCO.OneMinMaxAllBoundaryExpansionMass

/-!
# M3 / Proof 46: eliminate the coordinate sums in the boundary hazard

Pass A (mathematics): For a parent p of weight k, the total upward
boundary-choice mass is (n-k)/(|P|n) when k+1 is absent, and zero otherwise.
The downward mass is k/(|P|n) when k-1 is absent, and zero otherwise.
At a fixed coordinate the two cases are disjoint, so summing over all
coordinates and parents yields the exact occupancy-dependent expression.
This is the missing representation from which level-sensitive harmonic
bounds can be investigated. It does NOT yet prove the published bound.

Pass B (Lean): Split the outer Finset sum and the upper/lower Boolean
conditions. Rewrite filtered index sums using the already certified
`oneMinMax_upper_boundary_choice_mass_eq` and its lower counterpart.
No probabilistic independence, population-interval closure or new axioms.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Exact upward/downward missing-neighbor occupancy expression for the
actual uniform parent/coordinate choice mass. -/
theorem oneMinMax_allBoundaryChoiceMass_eq_occupancy {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxAllBoundaryChoiceMass population =
      ∑ parent ∈ population,
        ((if ECRuntime.oneCount parent + 1 ∉ representedWeights population
          then ((n - ECRuntime.oneCount parent : Nat) : Real) /
            ((population.card : Real) * (n : Real)) else 0) +
         (if ECRuntime.oneCount parent - 1 ∉ representedWeights population
          then (ECRuntime.oneCount parent : Real) /
            ((population.card : Real) * (n : Real)) else 0)) := by
  classical
  unfold oneMinMaxAllBoundaryChoiceMass
  apply Finset.sum_congr rfl
  intro parent _hp
  rw [Finset.sum_add_distrib]
  have hupper :
      (∑ i : Fin n,
        if ECRuntime.oneCount parent + 1 ∉ representedWeights population ∧
             parent i = false then
          (1 / ((population.card : Real) * (n : Real)) : Real) else 0) =
      if ECRuntime.oneCount parent + 1 ∉ representedWeights population
      then ((n - ECRuntime.oneCount parent : Nat) : Real) /
        ((population.card : Real) * (n : Real)) else 0 := by
    by_cases hm : ECRuntime.oneCount parent + 1 ∉ representedWeights population
    · rw [if_pos hm]
      calc
        (∑ i : Fin n,
          if ECRuntime.oneCount parent + 1 ∉ representedWeights population ∧
               parent i = false then
            (1 / ((population.card : Real) * (n : Real)) : Real) else 0) =
          ∑ i : Fin n, if parent i = false then
            (1 / ((population.card : Real) * (n : Real)) : Real) else 0 := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hb : parent i = false <;> simp [hm, hb]
        _ = ∑ i ∈ ECRuntime.zeroPositions parent,
            (1 / ((population.card : Real) * (n : Real)) : Real) := by
              unfold ECRuntime.zeroPositions
              rw [Finset.sum_filter]
        _ = _ := oneMinMax_upper_boundary_choice_mass_eq population parent
    · simp [hm]
  have hlower :
      (∑ i : Fin n,
        if ECRuntime.oneCount parent - 1 ∉ representedWeights population ∧
             parent i = true then
          (1 / ((population.card : Real) * (n : Real)) : Real) else 0) =
      if ECRuntime.oneCount parent - 1 ∉ representedWeights population
      then (ECRuntime.oneCount parent : Real) /
        ((population.card : Real) * (n : Real)) else 0 := by
    by_cases hm : ECRuntime.oneCount parent - 1 ∉ representedWeights population
    · rw [if_pos hm]
      calc
        (∑ i : Fin n,
          if ECRuntime.oneCount parent - 1 ∉ representedWeights population ∧
               parent i = true then
            (1 / ((population.card : Real) * (n : Real)) : Real) else 0) =
          ∑ i : Fin n, if parent i = true then
            (1 / ((population.card : Real) * (n : Real)) : Real) else 0 := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hb : parent i = true <;> simp [hm, hb]
        _ = ∑ i ∈ oneMinMaxOnePositions parent,
            (1 / ((population.card : Real) * (n : Real)) : Real) := by
              unfold oneMinMaxOnePositions
              rw [Finset.sum_filter]
        _ = _ := oneMinMax_lower_boundary_choice_mass_eq population parent
    · simp [hm]
  rw [hupper, hlower]

end ECRuntimeMOCO
