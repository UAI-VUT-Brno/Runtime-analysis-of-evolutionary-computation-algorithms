import ECRuntimeMOCO.LOTZSourceUniformRemainingRuntime
import ECRuntime.FiniteRuntimeSurvivalSupport
import ECRuntime.ConstantExitRuntime
import Mathlib

/-!
M2-B5x, source-level first block tail.  The owner-certified bound on
remaining expectation holds for every *valid* genuine SEMO population, not
only singleton initializations.  We derive a uniform probability of not
reaching the genuine Pareto target after 6(n+1)^3 mutation iterations.

This uses the finite-state survival and truncated-runtime semantics and the
original genotype transition matrix.  No independent holding-time or
independent-block claim is introduced.  The subsequent full geometric tail
requires the finite-survival Chapman-Kolmogorov formula and closure of the
valid-population invariant at all block boundaries.  Neither is silently
assumed in this module.  New unverified owner-HPC candidate.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

open scoped BigOperators

/-- Survival monotonicity for any genuinely stochastic finite-state matrix.
Kept paper-locally because the analogous verified Stage133 helper is private. -/
private theorem lotz_block_survival_succ_le
    {α : Type*} [Fintype α]
    (P : ECRuntime.TransitionMatrix α) (level : Set α)
    [DecidablePred (fun x => x ∈ level)]
    (hP : ECRuntime.IsStochastic P) :
    ∀ t (x : α), ECRuntime.finiteLevelSurvival P level (t + 1) x ≤
      ECRuntime.finiteLevelSurvival P level t x := by
  have hleone : ∀ t (x : α), ECRuntime.finiteLevelSurvival P level t x ≤ 1 := by
    intro t
    induction t with
    | zero =>
        intro x
        by_cases hx : x ∈ level
        · simp [ECRuntime.finiteLevelSurvival_zero_of_mem P level x hx]
        · simp [ECRuntime.finiteLevelSurvival_zero_of_not_mem P level x hx]
    | succ t ih =>
        intro x
        by_cases hx : x ∈ level
        · rw [ECRuntime.finiteLevelSurvival_succ_of_mem P level t x hx]
          calc
            (∑ y, P x y * ECRuntime.finiteLevelSurvival P level t y) ≤
              ∑ y, P x y * (1 : Real) := by
                apply Finset.sum_le_sum
                intro y _
                exact mul_le_mul_of_nonneg_left (ih y) (hP.1 x y)
            _ = 1 := by simpa using hP.2 x
        · rw [ECRuntime.finiteLevelSurvival_succ_of_not_mem P level t x hx]
          norm_num
  intro t
  induction t with
  | zero =>
      intro x
      by_cases hx : x ∈ level
      · rw [ECRuntime.finiteLevelSurvival_zero_of_mem P level x hx]
        exact hleone 1 x
      · rw [ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level 0 x hx,
          ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level 1 x hx]
  | succ t ih =>
      intro x
      by_cases hx : x ∈ level
      · rw [ECRuntime.finiteLevelSurvival_succ_of_mem P level (t + 1) x hx,
          ECRuntime.finiteLevelSurvival_succ_of_mem P level t x hx]
        change ECRuntime.expectedValueAfter P
            (ECRuntime.finiteLevelSurvival P level (t + 1)) x ≤
          ECRuntime.expectedValueAfter P
            (ECRuntime.finiteLevelSurvival P level t) x
        exact ECRuntime.expectedValueAfter_mono P hP _ _ ih x
      · rw [ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level (t + 1) x hx,
          ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level (t + 2) x hx]

/-- Finite-horizon first-hitting survival at the end of a block, times
its length, is bounded by the actual expected truncated runtime. -/
private theorem lotz_block_length_mul_survival_le_runtime
    {α : Type*} [Fintype α]
    (P : ECRuntime.TransitionMatrix α) (target : Set α)
    [DecidablePred (fun x => x ∈ target)]
    (hP : ECRuntime.IsStochastic P) (t : Nat) (x : α) :
    (t : Real) * ECRuntime.finiteLevelSurvival P targetᶜ t x ≤
      ECRuntime.finiteHorizonRuntime P target t x := by
  classical
  rw [ECRuntime.candidate_finiteRuntime_eq_sum_survival P target t x]
  have hmono (k : Nat) (hk : k ≤ t) :
      ECRuntime.finiteLevelSurvival P targetᶜ t x ≤
        ECRuntime.finiteLevelSurvival P targetᶜ k x := by
    induction t, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih =>
        exact (lotz_block_survival_succ_le P targetᶜ hP t x).trans ih
  calc
    (t : Real) * ECRuntime.finiteLevelSurvival P targetᶜ t x =
        ∑ _k ∈ Finset.range t,
          ECRuntime.finiteLevelSurvival P targetᶜ t x := by
            simp [mul_comm]
    _ ≤ ∑ k ∈ Finset.range t,
          ECRuntime.finiteLevelSurvival P targetᶜ k x := by
      apply Finset.sum_le_sum
      intro k hk
      exact hmono k (Nat.le_of_lt (Finset.mem_range.mp hk))

/-- Source SEMO: every valid, potentially multi-individual archive has at
most one-half probability of remaining incomplete after a cubic block.
The bound holds for the *original* genuine genotype transition matrix. -/
theorem lotzSEMO_valid_firstBlock_survival_le_half
    (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
      lotzFullCanonicalTargetᶜ (6 * (n + 1) ^ 3) population ≤
        (1 : Real) / 2 := by
  classical
  let T : Nat := 6 * (n + 1) ^ 3
  let B : Real := 3 * ((n : Real) + 1) ^ 3
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB : 0 ≤ B := le_of_lt hBpos
  have hmean :
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget population ≤ ENNReal.ofReal B := by
    simpa only [B] using
      (lotzSEMO_valid_runtimeSup_le_uniform_cubic n hn population hvalid)
  have hfinite :
      ECRuntime.finiteHorizonRuntime (semoTotalTransition lotz)
        lotzFullCanonicalTarget T population ≤ B := by
    have hbound :=
      (ECRuntime.finiteHorizonRuntime_ofReal_le_runtimeSup
        (semoTotalTransition lotz) lotzFullCanonicalTarget T population).trans hmean
    have hnonneg := ECRuntime.finiteHorizonRuntime_nonneg
      (semoTotalTransition lotz) lotzFullCanonicalTarget
      (semoTotalTransition_stochastic lotz) T population
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa only [ENNReal.toReal_ofReal hnonneg,
      ENNReal.toReal_ofReal hB] using hreal
  have hsurv := lotz_block_length_mul_survival_le_runtime
      (semoTotalTransition lotz) lotzFullCanonicalTarget
      (semoTotalTransition_stochastic lotz) T population
  have hT : (T : Real) = 2 * B := by
    dsimp [T, B]
    push_cast
    ring
  rw [hT] at hsurv
  have hfactor :
      (2 * B) * ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
        lotzFullCanonicalTargetᶜ T population ≤ B :=
    hsurv.trans hfinite
  have hdouble : 0 < 2 * B := by positivity
  have hdiv :
      ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
        lotzFullCanonicalTargetᶜ T population ≤ B / (2 * B) := by
    apply (le_div_iff₀ hdouble).mpr
    simpa only [mul_comm] using hfactor
  have hratio : B / (2 * B) = (1 : Real) / 2 := by
    field_simp [ne_of_gt hBpos]
  simpa only [T, hratio] using hdiv

end ECRuntimeMOCO
