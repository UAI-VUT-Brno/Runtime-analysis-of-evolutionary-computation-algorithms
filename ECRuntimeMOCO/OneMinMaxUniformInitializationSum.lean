import ECRuntimeMOCO.OneMinMaxSingletonExactRuntime

/-!
M3-B6, source-paper correspondence, pass A: the paper draws the initial
individual uniformly over all bitstrings. The certified exact runtime holds
FOR EACH singleton, with identical value. Thus the sum of all conditional
runtime expectations is exactly the state-space size times the same budget.
This is a genuine reduction needed for averaging over the uniform law; it
is not yet a definition of the source's total evaluation-count random
variable (whose initialization evaluation contributes one).
Pass B: reuse the certified exact singleton result and Mathlib finite sums.
-/
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Every singleton initial genotype has the same true-kernel runtime,
so averaging over the finite uniform starting distribution cannot change
its expected offspring-iteration count. -/
theorem oneMinMax_singleton_runtime_sum_uniform {n : Nat} (hn : 0 < n) :
    (∑ parent : ECRuntime.BitString n,
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget ({parent} : Finset (ECRuntime.BitString n))) =
      (Fintype.card (ECRuntime.BitString n) : ENNReal) *
      ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) := by
  classical
  simp_rw [oneMinMax_singleton_exactRuntime hn]
  simp [Finset.sum_const, nsmul_eq_mul]

end ECRuntimeMOCO
