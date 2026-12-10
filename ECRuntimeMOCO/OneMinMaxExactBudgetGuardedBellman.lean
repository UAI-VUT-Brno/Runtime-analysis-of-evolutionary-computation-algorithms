import ECRuntimeMOCO.OneMinMaxExactBudgetBellman
import ECRuntimeMOCO.OneMinMaxIntervalKernelInvariant
import ECRuntimeMOCO.OneMinMaxHarmonicRuntime

/-!
# M3 / Proof 73: global Bellman certificate on the actual SEMO state space

Pass A. The exact budget R_n(m) = n(n+1) H_m - nm increases by 1/p_m
when m increases by one, where p_m=m/[n(n+1-m)] is the genuine SEMO
expansion probability on a nonempty weight-unique interval archive. Thus
R_n(m) is nonnegative for every reachable 0 <= m <= n. The closed set of
valid interval archives permits a globally defined, nonnegative potential:
set it to zero outside the invariant and enlarge the target to include
those states. At all states outside the enlarged target the actual-kernel
Bellman equation follows from the Proof 73 repaired budget Bellman equality;
positive-mass successors remain in the invariant. This establishes the
necessary global Bellman premises without asserting finite hitting from
invalid states or assuming independent geometric waiting times.

The *exact runtime theorem remains open*: it requires finite hitting for
this enlarged target on all states and closed-invariant transport back to
true front discovery from a singleton start. This candidate is unverified
until independent HPC compilation, exact-type and transitive axiom checks.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- State invariant under positive-probability true SEMO transitions. -/
def oneMinMaxValidInterval {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  oneMinMaxValid population ∧ oneMinMaxIntervalWeights population

/-- Outside this target, the genuine SEMO kernel stays in the valid interval
class and the missing-level count is positive. -/
def oneMinMaxIntervalResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ oneMinMaxValidInterval population ∨
    oneMinMaxMissingCount population = 0}

/-- Global extension of the exact Bellman budget, zero on invalid or
noninterval states (unreachable from the intended singleton start). -/
noncomputable def oneMinMaxGuardedExactBudget {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if oneMinMaxValidInterval population then
    oneMinMaxExactBudget n (oneMinMaxMissingCount population) else 0

/-- The exact budget is nonnegative for every missing-level count attainable
from a nonempty weight-unique archive, without treating the runtime as an
independent sum of geometric random variables. -/
theorem oneMinMaxExactBudget_nonneg_of_le (n m : Nat) (hmle : m ≤ n) :
    0 ≤ oneMinMaxExactBudget n m := by
  have hmain : ∀ j : Nat, j ≤ n → 0 ≤ oneMinMaxExactBudget n j := by
    intro j
    induction j with
    | zero =>
        intro _
        simp [oneMinMaxExactBudget]
    | succ k ih =>
        intro hle
        have hn : 0 < n := by omega
        have hk : k ≤ n := by omega
        have hdenNat : 0 < n + 1 - (k + 1) := by omega
        have hdenpos : (0 : Real) <
            ((n + 1 - (k + 1) : Nat) : Real) := by
          exact_mod_cast hdenNat
        have hnpos : (0 : Real) < (n : Real) := by
          exact_mod_cast hn
        have hp : (0 : Real) <
            ((k + 1 : Nat) : Real) /
              (((n + 1 - (k + 1) : Nat) : Real) * (n : Real)) := by
          exact div_pos (by positivity) (mul_pos hdenpos hnpos)
        have hstep :
            (((k + 1 : Nat) : Real) /
              (((n + 1 - (k + 1) : Nat) : Real) * (n : Real))) *
              (oneMinMaxExactBudget n (k + 1) - oneMinMaxExactBudget n k) = 1 := by
          simpa only [show k + 1 - 1 = k by omega] using
            (oneMinMaxExactBudget_decrement_probability_mul n (k + 1)
              hn (by omega) hle)
        have hdiff : 0 < oneMinMaxExactBudget n (k + 1) -
            oneMinMaxExactBudget n k := by
          by_contra hnot
          have hnonpos : oneMinMaxExactBudget n (k + 1) -
              oneMinMaxExactBudget n k ≤ 0 := le_of_not_gt hnot
          have hprod := mul_nonpos_of_nonneg_of_nonpos hp.le hnonpos
          linarith
        linarith [ih hk]
  exact hmain m hmle

/-- The guarded certificate is nonnegative on the whole finite population
space. -/
theorem oneMinMaxGuardedExactBudget_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxGuardedExactBudget population := by
  classical
  by_cases hv : oneMinMaxValidInterval population
  · simp only [oneMinMaxGuardedExactBudget, if_pos hv]
    exact oneMinMaxExactBudget_nonneg_of_le n _
      (oneMinMaxMissingCount_le_n_of_valid population hv.1)
  · simp [oneMinMaxGuardedExactBudget, hv]

/-- Complete or excluded states have zero proposed exact runtime. -/
theorem oneMinMaxGuardedExactBudget_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ oneMinMaxIntervalResolvedOrInvalid) :
    oneMinMaxGuardedExactBudget population = 0 := by
  classical
  change ¬ oneMinMaxValidInterval population ∨
    oneMinMaxMissingCount population = 0 at htarget
  rcases htarget with hbad | hzero
  · simp [oneMinMaxGuardedExactBudget, hbad]
  · by_cases hv : oneMinMaxValidInterval population
    · simp [oneMinMaxGuardedExactBudget, hv, hzero, oneMinMaxExactBudget]
    · simp [oneMinMaxGuardedExactBudget, hv]

/-- Full-state Bellman identity for the guarded certificate and the genuine
SEMO transition matrix, outside the explicit enlarged target. -/
theorem oneMinMaxGuardedExactBudget_bellman {n : Nat}
    (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ oneMinMaxIntervalResolvedOrInvalid) :
    oneMinMaxGuardedExactBudget population =
      1 + ECRuntime.expectedValueAfter (semoTotalTransition oneMinMax)
        oneMinMaxGuardedExactBudget population := by
  classical
  have hv : oneMinMaxValidInterval population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hm : 0 < oneMinMaxMissingCount population := by
    by_contra hbad
    have hz : oneMinMaxMissingCount population = 0 := by omega
    exact houtside (Or.inr hz)
  have hcore := oneMinMax_interval_exactBudget_bellman
    population hv.1 hv.2 hn hm
  calc
    oneMinMaxGuardedExactBudget population =
        oneMinMaxExactBudget n (oneMinMaxMissingCount population) := by
          simp [oneMinMaxGuardedExactBudget, hv]
    _ = 1 + ECRuntime.expectedValueAfter (semoTotalTransition oneMinMax)
          (fun next : Finset (ECRuntime.BitString n) =>
            oneMinMaxExactBudget n (oneMinMaxMissingCount next)) population := hcore
    _ = 1 + ECRuntime.expectedValueAfter (semoTotalTransition oneMinMax)
          oneMinMaxGuardedExactBudget population := by
      apply congrArg (fun z : Real => 1 + z)
      unfold ECRuntime.expectedValueAfter
      apply Finset.sum_congr rfl
      intro next _
      by_cases hw : semoTotalTransition oneMinMax population next = 0
      · simp [hw]
      · have hnext : oneMinMaxValidInterval next :=
          oneMinMax_interval_valid_successor_of_positive_weight
            population next hn hv.1 hv.2 hw
        simp only [oneMinMaxGuardedExactBudget, if_pos hnext]

end ECRuntimeMOCO
