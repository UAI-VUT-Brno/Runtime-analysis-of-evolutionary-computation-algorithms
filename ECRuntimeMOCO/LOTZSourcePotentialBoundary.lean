import ECRuntimeMOCO.LOTZActualIntervalDriftBudget

/-!
M2-B5p: the *same source-row potential* used for the actual SEMO drift
is nonnegative throughout the genuine feasible interval-cardinality range,
vanishes at the full Pareto front, and has a cubic singleton-front budget.

Pass A. Factor `n(n+1)-(m-1)m = (n+1-m)(n+m)`. Both factors are
nonnegative when `m <= n+1`. This discharges the nonnegative/terminal
hypotheses of the already certified generic additive-drift runtime lower
theorem, without replacing the original genotype transition matrix.
The open next task is to lift the actual one-row inequality to a guarded
potential over all genotype archive states and apply the finite-state lower
hitting-time theorem on the reachable canonical-interval class.

Pass B. Reuse the existing M2 source potential and elementary Mathlib real
arithmetic; do not repeat stochastic transition arguments.
-/

namespace ECRuntimeMOCO

/-- A feasible LOTZ interval-size budget is nonnegative, including n = 0. -/
theorem lotzSourceLowerPotential_nonneg (n m : Nat) (hm : m ≤ n + 1) :
    0 ≤ lotzSourceLowerPotential n m := by
  have hfirst : 0 ≤ ((n : Real) + 1 - (m : Real)) := by
    exact sub_nonneg.mpr (by exact_mod_cast hm)
  have hsecond : 0 ≤ ((n : Real) + (m : Real)) := by positivity
  unfold lotzSourceLowerPotential
  have hfactor :
      (n : Real) * ((n : Real) + 1) -
        ((m : Real) - 1) * (m : Real) =
      ((n : Real) + 1 - (m : Real)) * ((n : Real) + (m : Real)) := by
    ring
  rw [hfactor]
  exact mul_nonneg (by positivity) (mul_nonneg hfirst hsecond)

/-- The actual lower-bound potential vanishes exactly at complete-front size. -/
theorem lotzSourceLowerPotential_full (n : Nat) :
    lotzSourceLowerPotential n (n + 1) = 0 := by
  unfold lotzSourceLowerPotential
  push_cast
  ring

/-- The first front point carries a cubic-order source runtime budget. -/
theorem lotzSourceLowerPotential_singleton (n : Nat) :
    lotzSourceLowerPotential n 1 =
      (n : Real) ^ 2 * ((n : Real) + 1) / 8 := by
  unfold lotzSourceLowerPotential
  norm_num
  ring

end ECRuntimeMOCO
