import ECRuntimeMOCO.LOTZSourceUniformFirstBlockTail
import ECRuntimeMOCO.LOTZUnseededFirstCanonicalRuntime
import Mathlib

/-!
M2-B5y: the genuine Markov-chain geometric block survival estimate.

Pass A (mathematics): the one-block half-survival estimate applies to every
source-valid archive, including multi-individual archives. The actual SEMO
kernel preserves source validity at every positive-mass transition. For an
arbitrary finite stochastic matrix, we establish the killed-kernel comparison

  survival(t + block, x) <= c * survival(t, x)

on valid initial states when block-survival is uniformly <= c and the valid
set is closed under positive-mass transitions. The proof propagates the
bound along the TRUE one-step transition matrix; there are no independent
block or geometric holding-time hypotheses. Iterating the comparison gives
survival(r * block, x) <= c^r.

Pass B: reuse Proof137's owner-certified true-source valid-successor theorem
and the repaired Proof138 first-block half-survival candidate. The source
paper's exact hitting-time tail and evaluation-count constants still require
separate correspondence. This module is unverified until the owner HPC
compilation, frozen-statement, and transitive-axiom gates pass.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

open scoped BigOperators

/-- Uniform killed-chain block survival contracts the actual finite survival
at every later horizon. Validity is required only along nonzero source
transitions; invalid states may be absorbing in a totalized Markov kernel. -/
private theorem lotz_valid_survival_shift_le
    {alpha : Type*} [Fintype alpha]
    (P : ECRuntime.TransitionMatrix alpha) (level : Set alpha)
    [DecidablePred (fun x => x ∈ level)]
    (valid : alpha → Prop)
    (hP : ECRuntime.IsStochastic P)
    (hclosed : ∀ x y, valid x → P x y ≠ 0 → valid y)
    (block : Nat) (c : Real)
    (hblock : ∀ x, valid x →
      ECRuntime.finiteLevelSurvival P level block x ≤ c) :
    ∀ t x, valid x →
      ECRuntime.finiteLevelSurvival P level (t + block) x ≤
        c * ECRuntime.finiteLevelSurvival P level t x := by
  intro t
  induction t with
  | zero =>
      intro x hx
      by_cases hlevel : x ∈ level
      · simpa only [Nat.zero_add,
          ECRuntime.finiteLevelSurvival_zero_of_mem P level x hlevel,
          mul_one] using hblock x hx
      · rw [Nat.zero_add,
          ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level block x hlevel,
          ECRuntime.finiteLevelSurvival_zero_of_not_mem P level x hlevel]
        simp
  | succ t ih =>
      intro x hx
      by_cases hlevel : x ∈ level
      · rw [Nat.succ_add,
          ECRuntime.finiteLevelSurvival_succ_of_mem P level (t + block) x hlevel,
          ECRuntime.finiteLevelSurvival_succ_of_mem P level t x hlevel]
        calc
          (∑ y, P x y * ECRuntime.finiteLevelSurvival P level (t + block) y) ≤
              ∑ y, P x y * (c * ECRuntime.finiteLevelSurvival P level t y) := by
                apply Finset.sum_le_sum
                intro y _
                by_cases hmass : P x y = 0
                · simp [hmass]
                · exact mul_le_mul_of_nonneg_left
                    (ih y (hclosed x y hx hmass)) (hP.1 x y)
          _ = c * (∑ y, P x y * ECRuntime.finiteLevelSurvival P level t y) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro y _
                ring
      · rw [ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level
          (Nat.succ t + block) x hlevel,
          ECRuntime.finiteLevelSurvival_eq_zero_of_not_mem P level
          (Nat.succ t) x hlevel]
        simp

/-- The literal one-bit SEMO has a geometric tail over fixed cubic-size
blocks, starting from ANY valid (potentially multi-individual) archive.
This is a genuine killed-chain recursion, not an independence assertion. -/
theorem lotzSEMO_valid_geometricBlock_survival_le
    (n : Nat) (hn : 0 < n) (r : Nat)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
      lotzFullCanonicalTargetᶜ (r * (6 * (n + 1) ^ 3)) population ≤
        ((1 : Real) / 2) ^ r := by
  classical
  let block : Nat := 6 * (n + 1) ^ 3
  have hshift := lotz_valid_survival_shift_le
    (semoTotalTransition lotz) lotzFullCanonicalTargetᶜ
    lotzUnseededValid (semoTotalTransition_stochastic lotz)
    (fun x y hx hmass => lotzUnseededValid_successor x y hn hx hmass)
    block ((1 : Real) / 2)
    (fun x hx => by
      simpa only [block] using
        lotzSEMO_valid_firstBlock_survival_le_half n hn x hx)
  have hpow : ∀ k (x : Finset (ECRuntime.BitString n)),
      lotzUnseededValid x →
      ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
        lotzFullCanonicalTargetᶜ (k * block) x ≤ ((1 : Real) / 2) ^ k := by
    intro k
    induction k with
    | zero =>
        intro x hx
        have hzero : ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
            lotzFullCanonicalTargetᶜ 0 x ≤ (1 : Real) := by
          by_cases hlevel : x ∈ lotzFullCanonicalTargetᶜ
          · simp [ECRuntime.finiteLevelSurvival_zero_of_mem _ _ x hlevel]
          · simp [ECRuntime.finiteLevelSurvival_zero_of_not_mem _ _ x hlevel]
        simpa only [Nat.zero_mul, pow_zero] using hzero
    | succ k ih =>
        intro x hx
        have hstep := hshift (k * block) x hx
        have hsmaller := ih x hx
        calc
          ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
              lotzFullCanonicalTargetᶜ (Nat.succ k * block) x =
              ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
                lotzFullCanonicalTargetᶜ (k * block + block) x := by
                  simp only [Nat.succ_mul]
          _ ≤ ((1 : Real) / 2) *
                ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
                  lotzFullCanonicalTargetᶜ (k * block) x := hstep
          _ ≤ ((1 : Real) / 2) * (((1 : Real) / 2) ^ k) :=
                mul_le_mul_of_nonneg_left hsmaller (by norm_num)
          _ = ((1 : Real) / 2) ^ (Nat.succ k) := by
                rw [pow_succ]
                ring
  simpa only [block] using hpow r population hvalid

end ECRuntimeMOCO
