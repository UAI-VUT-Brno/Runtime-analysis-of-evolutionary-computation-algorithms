import ECRuntimeMOCO.OneMinMaxExactBudgetGuardedBellman
import ECRuntimeMOCO.OneMinMaxIntervalKernelInvariant
import ECRuntimeMOCO.OneMinMaxHarmonicRuntime
import ECRuntime.BellmanFiniteExactRuntime
import ECRuntime.GenericTargetRuntimeAntitonicity

/-!
# M3 B5: exact genuine-SEMO expected completion runtime

Pass A: The guarded Bellman solution is nonnegative, zero at the enlarged
target and satisfies the equality at all other states. Its super-solution
inequality bounds the actual unrestricted `runtimeSup` globally, including
invalid states which are already inside the enlarged target. This proves
the finite-hitting premise of the previously kernel-verified exact Bellman
runtime theorem; it is NOT an independent-geometric waiting-time argument.

The verified positive-weight interval invariant then transports the result
from the enlarged auxiliary target back to genuine full-front completion
for any valid interval initial state. The singleton-start formula follows
when the initial archive has exactly one represented weight.

Pass B: reuse ECRuntime's `stage127_bellman_gives_runtime_upperBound`,
`proposed_exactRuntime_of_bellmanAndFiniteHitting` and
`runtimeSup_eq_of_closed_invariant`. This candidate is blocked on the
independently pending guarded Bellman certificate; do not promote early.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Global exact runtime identity for the guarded valid-interval target.
Finite hitting is *derived* from the Bellman super-solution, not assumed. -/
theorem oneMinMax_guarded_exactRuntime_eq_budget {n : Nat}
    (hn : 0 < n) (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxIntervalResolvedOrInvalid start =
      ENNReal.ofReal (oneMinMaxGuardedExactBudget start) := by
  classical
  have hP : ECRuntime.IsStochastic
      (semoTotalTransition (oneMinMax (n := n))) :=
    semoTotalTransition_stochastic (oneMinMax (n := n))
  have hfinite : ∀ x : Finset (ECRuntime.BitString n),
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxIntervalResolvedOrInvalid x ≠ ⊤ := by
    intro x
    have hupper := ECRuntime.stage127_bellman_gives_runtime_upperBound
      (semoTotalTransition oneMinMax) oneMinMaxIntervalResolvedOrInvalid
      hP oneMinMaxGuardedExactBudget
      oneMinMaxGuardedExactBudget_nonneg
      oneMinMaxGuardedExactBudget_zero_on_target
      (oneMinMaxGuardedExactBudget_bellman hn) x
    have hbound : ENNReal.ofReal (oneMinMaxGuardedExactBudget x) < ⊤ := by
      simp
    exact (lt_of_le_of_lt hupper hbound).ne
  exact ECRuntime.proposed_exactRuntime_of_bellmanAndFiniteHitting
    (semoTotalTransition oneMinMax) oneMinMaxIntervalResolvedOrInvalid
    hP oneMinMaxGuardedExactBudget
    oneMinMaxGuardedExactBudget_nonneg
    oneMinMaxGuardedExactBudget_zero_on_target
    (oneMinMaxGuardedExactBudget_bellman hn) hfinite start

/-- Exact expected genuine front-completion runtime for ALL valid interval
starts. In particular this contains the singleton-start source case. -/
theorem oneMinMax_interval_exactRuntime_eq_budget {n : Nat}
    (hn : 0 < n) (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValidInterval start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start =
      ENNReal.ofReal
        (oneMinMaxExactBudget n (oneMinMaxMissingCount start)) := by
  classical
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValidInterval q}) :
      (p ∈ oneMinMaxCompleteTarget ↔
        p ∈ oneMinMaxIntervalResolvedOrInvalid) := by
    change oneMinMaxValidInterval p at hp
    change (oneMinMaxMissingCount p = 0) ↔
      (¬ oneMinMaxValidInterval p ∨ oneMinMaxMissingCount p = 0)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValidInterval q})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | oneMinMaxValidInterval r}) :
      semoTotalTransition oneMinMax p q = 0 := by
    change oneMinMaxValidInterval p at hp
    change ¬ oneMinMaxValidInterval q at hq
    by_contra hpositive
    exact hq (oneMinMax_interval_valid_successor_of_positive_weight
      p q hn hp.1 hp.2 hpositive)
  have heq := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition oneMinMax)
    {p : Finset (ECRuntime.BitString n) | oneMinMaxValidInterval p}
    oneMinMaxCompleteTarget oneMinMaxIntervalResolvedOrInvalid
    hagrees hclosed start hstart
  calc
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget start =
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxIntervalResolvedOrInvalid start := heq
    _ = ENNReal.ofReal (oneMinMaxGuardedExactBudget start) :=
      oneMinMax_guarded_exactRuntime_eq_budget hn start
    _ = ENNReal.ofReal
          (oneMinMaxExactBudget n (oneMinMaxMissingCount start)) := by
      simp [oneMinMaxGuardedExactBudget, hstart]

end ECRuntimeMOCO
