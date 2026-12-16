import ECRuntime.IndependentBitFactorialMoment
import ECRuntime.HistoryMutationSurvivalComparison
import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators
namespace ECRuntime

/-! P10: actual finite mask and selected-progress tails needed before the
stopped logarithmic drift argument. Bounds retain the mutation-rate factor. -/

/-- The actual independent-bit mask law obeys the factorial-subset union
bound, including threshold zero and thresholds larger than the dimension. -/
theorem independentBitMask_card_tail_le {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    finiteEventMass (mutationMaskWeight p) (fun M : MutationMask n => r ≤ M.card) ≤
      (Nat.choose n r : ℝ) * p ^ r := by
  classical
  have hmoment :
      (∑ M : MutationMask n, mutationMaskWeight p M * (Nat.choose M.card r : ℝ)) =
        (Nat.choose n r : ℝ) * p ^ r := by
    simpa using independentBitMask_mixedSubsetMoment p
      (Finset.univ : MutationMask n) ∅ ∅ (by simp) (by simp) (by simp) r
  calc
    _ = ∑ M : MutationMask n, if r ≤ M.card then mutationMaskWeight p M else 0 := by
      simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
    _ ≤ ∑ M : MutationMask n, mutationMaskWeight p M * (Nat.choose M.card r : ℝ) := by
      apply Finset.sum_le_sum
      intro M _
      have hw := mutationMaskWeight_nonneg hp0 hp1 M
      by_cases hr : r ≤ M.card
      · rw [if_pos hr]
        have hc : (1 : ℝ) ≤ (Nat.choose M.card r : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hr)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hw
      · rw [if_neg hr]
        exact mul_nonneg hw (Nat.cast_nonneg _)
    _ = _ := hmoment

/-- Factor the standard binomial estimate without losing the rate p. -/
private theorem choose_mul_pow_le_factored {n r : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hr : 0 < r) :
    (Nat.choose n r : ℝ) * p ^ r ≤
      (n : ℝ) * p * ((n : ℝ) * p) ^ (r - 1) / (r.factorial : ℝ) := by
  have hc : (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r n
  have hpow : ((n : ℝ) * p) ^ r =
      ((n : ℝ) * p) ^ (r - 1) * ((n : ℝ) * p) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  calc
    _ ≤ ((n : ℝ) ^ r / (r.factorial : ℝ)) * p ^ r :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 r)
    _ = ((n : ℝ) * p) ^ r / (r.factorial : ℝ) := by rw [mul_pow]; ring
    _ = _ := by rw [hpow]; ring

/-- Every selected count decrease needs at least that many flipped coordinates. -/
private theorem minOneMax_selectedDecrease_le_mask_card {n : ℕ}
    (x : BitString n) (M : MutationMask n) :
    oneCount x - oneCount
      (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) ≤ M.card := by
  classical
  have hcard : (∑ j : Fin n, if j ∈ M then (1 : ℕ) else 0) = M.card := by
    rw [Finset.sum_ite_mem_eq]
    simp
  have hraw : oneCount x ≤ oneCount (mutateWithMask x M) + M.card := by
    unfold oneCount
    rw [← hcard, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ M <;> cases hxj : x j <;>
      simp [mutateWithMask, hj, hxj, flipBit, bitValue]
  have hs := minOneMax_selected_count x M
  omega

/-- Actual elitist OneMax has the factorial large-decrease bound. The
explicit factor p is retained, including for rates much smaller than 1/n;
all accepted multibit improvements are included. -/
theorem minOneMax_largeDecrease_mass_le {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : BitString n) (r : ℕ) (hr : 0 < r) :
    finiteEventMass
      (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x)
      (fun y : BitString n => r ≤ oneCount x - oneCount y) ≤
      (n : ℝ) * p * ((n : ℝ) * p) ^ (r - 1) / (r.factorial : ℝ) := by
  classical
  have hpush :
      finiteEventMass
        (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x)
        (fun y : BitString n => r ≤ oneCount x - oneCount y) =
      finiteEventMass (mutationMaskWeight p) (fun M : MutationMask n =>
        r ≤ oneCount x - oneCount
          (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M)) := by
    change finiteEventMass
      (pushforwardWeight (mutationMaskWeight p)
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x)) _ = _
    simpa only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq,
      mul_ite, mul_one, mul_zero] using
      pushforwardWeight_expectation (mutationMaskWeight p)
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x)
        (fun y => if r ≤ oneCount x - oneCount y then (1 : ℝ) else 0)
  rw [hpush]
  have hsubset :
      finiteEventMass (mutationMaskWeight p) (fun M : MutationMask n =>
        r ≤ oneCount x - oneCount
          (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M)) ≤
      finiteEventMass (mutationMaskWeight p) (fun M : MutationMask n => r ≤ M.card) := by
    simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
    apply Finset.sum_le_sum
    intro M _
    have hw := mutationMaskWeight_nonneg hp0 hp1 M
    by_cases he : r ≤ oneCount x - oneCount
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M)
    · have hm : r ≤ M.card := he.trans (minOneMax_selectedDecrease_le_mask_card x M)
      simp [he, hm]
    · by_cases hm : r ≤ M.card <;> simp [he, hm, hw]
  exact hsubset.trans ((independentBitMask_card_tail_le hp0 hp1 r).trans
    (choose_mul_pow_le_factored hp0 hr))

end ECRuntime
