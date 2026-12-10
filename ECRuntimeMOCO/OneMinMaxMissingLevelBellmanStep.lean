import ECRuntimeMOCO.OneMinMaxMissingLevelTransitionLaw
import ECRuntimeMOCO.OneMinMaxIntervalKernelInvariant
import ECRuntime.Drift

/-!
# M3 / Proof 72: zero-diagnostic repair of the actual-kernel Bellman expectation

Pass A (mathematics). Let m be the missing-level count of a nonempty,
weight-unique interval archive under the *actual* SEMO transition matrix.
Every positive-mass transition either preserves m or decreases it by one.
The certified real-kernel decrement mass is p=m/[n(n+1-m)]. Therefore,
for any observable f of the missing-level count,

 E[f(m_next) | P] = f(m) + p * (f(m-1)-f(m)).

This is an exact *conditional* one-step identity for the source algorithm,
not an independent-geometric-wait assumption and not a proxy chain.
The next critical step is to insert the exact harmonic-minus-linear
Bellman budget, verify its arithmetic increment, and establish its
unrestricted runtime interpretation by verified finite-state machinery.

Pass B (Lean). Use the HPC-certified true-kernel skip-free transition,
exact decrement probability, and stochastic row sum. The zero-mass case
is eliminated pointwise before summing. Reuse `ECRuntime.expectedValueAfter`,
`Finset.sum_add_distrib`, `Finset.sum_mul`, and `omega` from Mathlib. Proof 72 replaces only the two unnecessary sequence-focus combinators identified
by the Proof 71 HPC linter; both original theorem types remain identical.
This candidate remains unpromoted until all HPC gates pass.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The exact one-step expected observable of the missing OneMinMax weights
for a genuine valid interval SEMO archive. All nonzero-mass successors are
accounted for, not only selected representative transitions. -/
theorem oneMinMax_interval_missingCount_expectedValue_twoPoint {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid population)
    (hinterval : oneMinMaxIntervalWeights population)
    (hn : 0 < n)
    (f : Nat → Real) :
    ECRuntime.expectedValueAfter (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        f (oneMinMaxMissingCount next)) population =
    f (oneMinMaxMissingCount population) +
      ((oneMinMaxMissingCount population : Real) /
        (((n + 1 - oneMinMaxMissingCount population : Nat) : Real) *
          (n : Real))) *
      (f (oneMinMaxMissingCount population - 1) -
        f (oneMinMaxMissingCount population)) := by
  classical
  let m : Nat := oneMinMaxMissingCount population
  let w : Finset (ECRuntime.BitString n) → Real :=
    fun next => semoTotalTransition oneMinMax population next
  have hrow : (∑ next : Finset (ECRuntime.BitString n), w next) = 1 :=
    (semoTotalTransition_stochastic oneMinMax).2 population
  have hmass :
      (∑ next : Finset (ECRuntime.BitString n),
        if oneMinMaxMissingCount next + 1 = m then w next else 0) =
        (m : Real) / (((n + 1 - m : Nat) : Real) * (n : Real)) :=
    oneMinMax_interval_missingCount_drop_probability
      population hvalid hinterval hn
  have hpoint (next : Finset (ECRuntime.BitString n)) :
      w next * f (oneMinMaxMissingCount next) =
      w next * f m +
        (if oneMinMaxMissingCount next + 1 = m then w next else 0) *
          (f (m - 1) - f m) := by
    by_cases hz : w next = 0
    · simp [hz]
    · by_cases hd : oneMinMaxMissingCount next + 1 = m
      · have heq : oneMinMaxMissingCount next = m - 1 := by omega
        -- Reduce the original conditional before rewriting its index.
        -- Rewriting the index first obscures the `if_pos` proposition.
        rw [if_pos hd, heq]; ring
      · have heq : oneMinMaxMissingCount next = m := by
          rcases oneMinMax_missingCount_kernel_skipFree
              population next hvalid.1 hn hz with h | h
          · exact h
          · exact False.elim (hd h)
        -- The original event is false; only then replace the count by m.
        rw [if_neg hd, heq]; simp only [zero_mul, add_zero]
  change (∑ next : Finset (ECRuntime.BitString n),
      w next * f (oneMinMaxMissingCount next)) =
    f m + ((m : Real) / (((n + 1 - m : Nat) : Real) * (n : Real))) *
      (f (m - 1) - f m)
  calc
    (∑ next : Finset (ECRuntime.BitString n),
      w next * f (oneMinMaxMissingCount next)) =
        ∑ next : Finset (ECRuntime.BitString n),
          (w next * f m +
            (if oneMinMaxMissingCount next + 1 = m then w next else 0) *
              (f (m - 1) - f m)) := by
                apply Finset.sum_congr rfl
                intro next _
                exact hpoint next
    _ = (∑ next : Finset (ECRuntime.BitString n), w next) * f m +
        (∑ next : Finset (ECRuntime.BitString n),
          if oneMinMaxMissingCount next + 1 = m then w next else 0) *
          (f (m - 1) - f m) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ = f m + ((m : Real) / (((n + 1 - m : Nat) : Real) * (n : Real))) *
          (f (m - 1) - f m) := by
            rw [hrow, hmass, one_mul]

end ECRuntimeMOCO
