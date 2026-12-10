import ECRuntimeMOCO.OneMinMaxMissingLevelBellmanStep
import ECRuntimeMOCO.OneMinMaxNonemptyCubicRuntime
import ECRuntime.FitnessLevel

/-!
# M3 / Proof 72: exact harmonic-minus-linear Bellman certificate

Pass A. For 1 ≤ m ≤ n missing OneMinMax levels, the actual SEMO
one-step decrement probability is p_m = m/[n(n+1-m)]. Define
  R_n(m) = n(n+1) H_m - nm.
The harmonic increment H_m - H_(m-1) = 1/m gives
  p_m (R_n(m) - R_n(m-1)) = 1.
The independently certified genuine-kernel two-point expectation (pending
Proof 72's zero-diagnostic recheck) then gives, at every valid interval
population with m>0,
  R_n(m) = 1 + E[R_n(m_next) | population].

This is a Bellman equality under the *real* SEMO transition matrix, not an
independent-geometric waiting-time assumption. It does not yet imply
unrestricted expected-runtime equality. The next mathematical obligation is
to use the existing certified finite-state Bellman exact-runtime machinery
to show that the terminal residual vanishes, preserving the reachable
valid-interval invariant and exact source initialization convention.

Pass B. Reuse `ECRuntime.harmonicReal` and Mathlib `harmonic_succ`, `omega`,
`field_simp` and `ring`; use the certified missing-count bound, not a new
model of the transition process. The two theorems below are *unverified*
until independent HPC compilation, frozen-type regression and axiom audit.
-/

namespace ECRuntimeMOCO

/-- The predicted number of SEMO steps to discover all remaining weights,
as a function of the missing-level count. This is a proposed exact Bellman
certificate; its infinite-horizon interpretation is still open. -/
noncomputable def oneMinMaxExactBudget (n m : Nat) : Real :=
  (n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal m -
    (n : Real) * (m : Real)

/-- The exact increment of the proposed Bellman budget is the reciprocal
of the genuine SEMO decrement probability, for 0<m≤n. -/
theorem oneMinMaxExactBudget_decrement_probability_mul
    (n m : Nat) (hn : 0 < n) (hm : 0 < m) (hmle : m ≤ n) :
    ((m : Real) / (((n + 1 - m : Nat) : Real) * (n : Real))) *
      (oneMinMaxExactBudget n m - oneMinMaxExactBudget n (m - 1)) = 1 := by
  cases m with
  | zero => omega
  | succ k =>
    have hk : k < n := by omega
    have hprev : Nat.succ k - 1 = k := by omega
    have hden : n + 1 - Nat.succ k = n - k := by omega
    have hcast : ((n - k : Nat) : Real) = (n : Real) - (k : Real) := by
      exact Nat.cast_sub (Nat.le_of_lt hk)
    have hharm : ECRuntime.harmonicReal (k + 1) =
        ECRuntime.harmonicReal k + (1 : Real) / ((k + 1 : Nat) : Real) := by
      simp only [ECRuntime.harmonicReal, harmonic_succ]
      push_cast
      ring
    have hkpos : (0 : Real) < ((k + 1 : Nat) : Real) := by positivity
    have hnpos : (0 : Real) < (n : Real) := by exact_mod_cast hn
    have hdiff : (0 : Real) < (n : Real) - (k : Real) := by
      have hkn : (k : Real) < (n : Real) := by exact_mod_cast hk
      linarith
    simp only [hprev, hden, oneMinMaxExactBudget]
    rw [hharm, hcast]
    push_cast
    field_simp [ne_of_gt hkpos, ne_of_gt hnpos, ne_of_gt hdiff]
    ring

/-- The harmonic-minus-linear budget satisfies the exact Bellman equation
at every nonterminal valid interval archive of the genuine SEMO kernel. -/
theorem oneMinMax_interval_exactBudget_bellman {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid population)
    (hinterval : oneMinMaxIntervalWeights population)
    (hn : 0 < n)
    (hm : 0 < oneMinMaxMissingCount population) :
    oneMinMaxExactBudget n (oneMinMaxMissingCount population) =
      1 + ECRuntime.expectedValueAfter (semoTotalTransition oneMinMax)
        (fun next : Finset (ECRuntime.BitString n) =>
          oneMinMaxExactBudget n (oneMinMaxMissingCount next)) population := by
  rw [oneMinMax_interval_missingCount_expectedValue_twoPoint
    population hvalid hinterval hn (oneMinMaxExactBudget n)]
  have hle : oneMinMaxMissingCount population ≤ n :=
    oneMinMaxMissingCount_le_n_of_valid population hvalid
  have hstep := oneMinMaxExactBudget_decrement_probability_mul n
    (oneMinMaxMissingCount population) hn hm hle
  nlinarith [hstep]

end ECRuntimeMOCO
