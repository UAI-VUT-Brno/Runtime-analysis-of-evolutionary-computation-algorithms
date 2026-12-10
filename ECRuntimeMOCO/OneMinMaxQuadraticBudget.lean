import ECRuntimeMOCO.OneMinMaxExactGuardedDrift
import ECRuntimeMOCO.OneMinMaxCardinalityDynamics

/-!
# M3 / Stage 608: quadratic waiting-time potential for actual OneMinMax SEMO

The current-size progress probability is at least `1/(|P| n)`. A useful
next potential therefore charges `n * |P|` for each remaining accepted
new-weight discovery, rather than charging every discovery the worst-case
`n * (n+1)`. The polynomial below encodes the cumulative charge exactly.
This module proves the local budget change under the actual SEMO selection
operator. Certifying its full stochastic drift and the global runtime
bound is a separate next step.
-/

namespace ECRuntimeMOCO

/-- Quadratic cumulative waiting-time budget, with a linear charge `n*c`
for advancing the represented-level cardinality from c to c+1. -/
noncomputable def oneMinMaxQuadraticBudget (n c : Nat) : Real :=
  (n : Real) / 2 *
    (((n + 1 : Nat) : Real) * (n : Real) -
      (c : Real) * ((c : Real) - 1))

/-- Exact local discrete derivative of the quadratic budget. -/
theorem oneMinMaxQuadraticBudget_succ (n c : Nat) :
    oneMinMaxQuadraticBudget n c -
      oneMinMaxQuadraticBudget n (c + 1) =
        (n : Real) * (c : Real) := by
  simp only [oneMinMaxQuadraticBudget, Nat.cast_add, Nat.cast_one]
  ring

/-- A OneMinMax SEMO selection step either leaves the waiting-time
budget unchanged (duplicate objective level) or decreases it by `n*|P|`.
No stochastic argument or unproved closure assumption is hidden here. -/
theorem oneMinMaxQuadraticBudget_select_decrease {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    oneMinMaxQuadraticBudget n population.card -
      oneMinMaxQuadraticBudget n (semoSelect oneMinMax population child).card =
      if ECRuntime.oneCount child ∈ representedWeights population
      then 0 else (n : Real) * (population.card : Real) := by
  classical
  rw [oneMinMax_select_card_eq_if]
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · simp [hseen]
  · simp only [if_neg hseen]
    exact oneMinMaxQuadraticBudget_succ n population.card

end ECRuntimeMOCO
