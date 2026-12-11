import ECRuntime.IndependentBitFactorialMoment
import ECRuntime.HistoryMutationSurvivalComparison
import ECRuntime.Drift

open scoped BigOperators
namespace ECRuntime

/-! P10: actual independent-bit progress for minimizing OneMax. Subset moments
retain the cost of detrimental flips and every accepted multibit improvement. -/

/-- A positive excess is bounded by a factorial subset count. -/
private theorem nat_sub_le_succ_mul_choose (a b : ℕ) :
    a - b ≤ (b + 1) * Nat.choose a (b + 1) := by
  by_cases hba : b < a
  · have ha : a - 1 + 1 = a := by omega
    have hc : 1 ≤ Nat.choose (a - 1) b :=
      Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hm : a ≤ a * Nat.choose (a - 1) b := by
      simpa only [mul_one] using Nat.mul_le_mul_left a hc
    have hid := Nat.add_one_mul_choose_eq (a - 1) b
    rw [ha] at hid
    calc
      a - b ≤ a := Nat.sub_le a b
      _ ≤ a * Nat.choose (a - 1) b := hm
      _ = (b + 1) * Nat.choose a (b + 1) := by
        simpa only [mul_comm] using hid
  · simp only [Nat.sub_eq_zero_of_le (by omega : a ≤ b)]
    exact Nat.zero_le _

/-- Fixing the detrimental-flip set is an explicit flip/untouched pattern. -/
private theorem zeroMaskPattern_iff {n : ℕ} (S B M : MutationMask n)
    (hB : B ⊆ Sᶜ) :
    Sᶜ ∩ M = B ↔ B ⊆ M ∧ Disjoint (Sᶜ \ B) M := by
  constructor
  · intro h
    constructor
    · intro i hi
      have : i ∈ Sᶜ ∩ M := by rw [h]; exact hi
      exact (Finset.mem_inter.mp this).2
    · apply Finset.disjoint_left.mpr
      intro i hi hiM
      obtain ⟨hiS, hiB⟩ := Finset.mem_sdiff.mp hi
      exact hiB (by rw [← h]; exact Finset.mem_inter.mpr ⟨hiS, hiM⟩)
  · rintro ⟨hBM, hd⟩
    ext i
    constructor
    · intro hi
      obtain ⟨hiS, hiM⟩ := Finset.mem_inter.mp hi
      by_contra hiB
      exact (Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hiS, hiB⟩)) hiM
    · intro hiB
      exact Finset.mem_inter.mpr ⟨hB hiB, hBM hiB⟩

/-- Bound progress for one exact detrimental-flip pattern by an actual mixed moment. -/
private theorem independentBitMask_fixedZero_progress_le {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S B : MutationMask n) (hS : 0 < S.card) (hB : B ⊆ Sᶜ) :
    (∑ M : MutationMask n, if Sᶜ ∩ M = B then mutationMaskWeight p M *
      (((S ∩ M).card - B.card : ℕ) : ℝ) else 0) ≤
      (S.card : ℝ) * p * ((S.card : ℝ) * p ^ 2) ^ B.card *
        (1 - p) ^ ((Sᶜ).card - B.card) := by
  classical
  let T : MutationMask n := Sᶜ \ B
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro i hiS hiB
    exact (Finset.mem_compl.mp (hB hiB)) hiS
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hiS hiT
    exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hiT).1) hiS
  have hBT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro i hiB hiT
    exact (Finset.mem_sdiff.mp hiT).2 hiB
  have hmoment := independentBitMask_mixedSubsetMoment p S B T hSB hST hBT (B.card + 1)
  have hTcard : T.card = (Sᶜ).card - B.card := Finset.card_sdiff_of_subset hB
  have hfirst :
      (∑ M : MutationMask n, if Sᶜ ∩ M = B then mutationMaskWeight p M *
        (((S ∩ M).card - B.card : ℕ) : ℝ) else 0) ≤
      ((B.card + 1 : ℕ) : ℝ) *
        (∑ M : MutationMask n, if B ⊆ M ∧ Disjoint T M then
          mutationMaskWeight p M * (Nat.choose (S ∩ M).card (B.card + 1) : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro M _
    change _ ≤ ((B.card + 1 : ℕ) : ℝ) *
      (if B ⊆ M ∧ Disjoint (Sᶜ \ B) M then _ else 0)
    by_cases he : Sᶜ ∩ M = B
    · rw [if_pos he, if_pos ((zeroMaskPattern_iff S B M hB).mp he)]
      have hc : (((S ∩ M).card - B.card : ℕ) : ℝ) ≤
          ((B.card + 1 : ℕ) : ℝ) * (Nat.choose (S ∩ M).card (B.card + 1) : ℝ) := by
        exact_mod_cast nat_sub_le_succ_mul_choose (S ∩ M).card B.card
      have hh := mul_le_mul_of_nonneg_left hc (mutationMaskWeight_nonneg hp0 hp1 M)
      nlinarith only [hh]
    · rw [if_neg he, if_neg (fun h => he ((zeroMaskPattern_iff S B M hB).mpr h))]
      simp
  have hidN := Nat.add_one_mul_choose_eq (S.card - 1) B.card
  have hi : S.card - 1 + 1 = S.card := by omega
  rw [hi] at hidN
  have hid : ((B.card + 1 : ℕ) : ℝ) * (Nat.choose S.card (B.card + 1) : ℝ) =
      (S.card : ℝ) * (Nat.choose (S.card - 1) B.card : ℝ) := by
    exact_mod_cast (by simpa only [mul_comm] using hidN.symm)
  have hchoose : (Nat.choose (S.card - 1) B.card : ℝ) ≤ (S.card : ℝ) ^ B.card := by
    exact_mod_cast (Nat.choose_le_pow (S.card - 1) B.card).trans
      (Nat.pow_le_pow_left (Nat.sub_le S.card 1) B.card)
  calc
    _ ≤ ((B.card + 1 : ℕ) : ℝ) *
        ((Nat.choose S.card (B.card + 1) : ℝ) * p ^ B.card * p ^ (B.card + 1) *
          (1 - p) ^ T.card) := by rw [← hmoment]; exact hfirst
    _ = (S.card : ℝ) * (Nat.choose (S.card - 1) B.card : ℝ) *
        p ^ B.card * p ^ (B.card + 1) * (1 - p) ^ T.card := by
      rw [← hid]
      ring
    _ ≤ (S.card : ℝ) * (S.card : ℝ) ^ B.card *
        p ^ B.card * p ^ (B.card + 1) * (1 - p) ^ T.card := by
      gcongr
    _ = _ := by
      rw [hTcard]
      simp only [mul_pow, pow_succ]
      ring

/-- Sum exact detrimental-flip patterns by the finite product expansion. -/
private theorem independentBitMask_subsetProgress_le {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : MutationMask n) :
    (∑ M : MutationMask n, mutationMaskWeight p M *
      (((S ∩ M).card - (Sᶜ ∩ M).card : ℕ) : ℝ)) ≤
      (S.card : ℝ) * p * (1 - p + (S.card : ℝ) * p ^ 2) ^ (Sᶜ).card := by
  classical
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst S
    simp
  have hS : 0 < S.card := Nat.pos_of_ne_zero hS0
  have hpart (M : MutationMask n) :
      (∑ B ∈ (Sᶜ).powerset, if Sᶜ ∩ M = B then mutationMaskWeight p M *
        (((S ∩ M).card - B.card : ℕ) : ℝ) else 0) =
      mutationMaskWeight p M * (((S ∩ M).card - (Sᶜ ∩ M).card : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single (Sᶜ ∩ M)]
    · simp
    · intro B _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_powerset.mpr Finset.inter_subset_left))
  have hpoly :
      (∑ B ∈ (Sᶜ).powerset, ((S.card : ℝ) * p ^ 2) ^ B.card *
        (1 - p) ^ ((Sᶜ).card - B.card)) =
      (1 - p + (S.card : ℝ) * p ^ 2) ^ (Sᶜ).card := by
    have hh := Finset.prod_add (fun _i : Fin n => (S.card : ℝ) * p ^ 2)
      (fun _i : Fin n => 1 - p) Sᶜ
    calc
      _ = ∑ B ∈ (Sᶜ).powerset,
          (∏ _i ∈ B, (S.card : ℝ) * p ^ 2) * ∏ _i ∈ Sᶜ \ B, (1 - p) := by
        apply Finset.sum_congr rfl
        intro B hB
        have hBZ := Finset.mem_powerset.mp hB
        simp [Finset.card_sdiff_of_subset hBZ]
      _ = ∏ _i ∈ Sᶜ, ((S.card : ℝ) * p ^ 2 + (1 - p)) := hh.symm
      _ = _ := by simp [add_comm]
  calc
    _ = ∑ M : MutationMask n, ∑ B ∈ (Sᶜ).powerset,
        if Sᶜ ∩ M = B then mutationMaskWeight p M *
          (((S ∩ M).card - B.card : ℕ) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro M _
      exact (hpart M).symm
    _ = ∑ B ∈ (Sᶜ).powerset, ∑ M : MutationMask n,
        if Sᶜ ∩ M = B then mutationMaskWeight p M *
          (((S ∩ M).card - B.card : ℕ) : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ B ∈ (Sᶜ).powerset,
        (S.card : ℝ) * p * ((S.card : ℝ) * p ^ 2) ^ B.card *
          (1 - p) ^ ((Sᶜ).card - B.card) := by
      apply Finset.sum_le_sum
      intro B hB
      exact independentBitMask_fixedZero_progress_le hp0 hp1 S B hS
        (Finset.mem_powerset.mp hB)
    _ = ((S.card : ℝ) * p) *
        (∑ B ∈ (Sᶜ).powerset, ((S.card : ℝ) * p ^ 2) ^ B.card *
          (1 - p) ^ ((Sᶜ).card - B.card)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      ring
    _ = _ := by rw [hpoly]

/-- Coordinates that contribute to the minimizing OneMax count. -/
def oneCoordinateSet {n : ℕ} (x : BitString n) : MutationMask n :=
  Finset.univ.filter (fun i => x i = true)

/-- The contributing coordinate block has exactly the actual one-count. -/
theorem oneCoordinateSet_card {n : ℕ} (x : BitString n) :
    (oneCoordinateSet x).card = oneCount x := by
  classical
  rw [Finset.card_eq_sum_ones]
  unfold oneCoordinateSet oneCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp [bitValue]

/-- Elitist selected progress equals the positive excess of beneficial flips. -/
theorem minOneMax_maskProgress_eq_subsetLoss {n : ℕ}
    (x : BitString n) (M : MutationMask n) :
    (oneCount x : ℝ) -
      (oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) : ℝ) =
      ((((oneCoordinateSet x ∩ M).card - ((oneCoordinateSet x)ᶜ ∩ M).card : ℕ)) : ℝ) := by
  classical
  let S := oneCoordinateSet x
  have hcard (T : MutationMask n) :
      (∑ j : Fin n, if j ∈ T then (1 : ℕ) else 0) = T.card := by
    rw [Finset.sum_ite_mem_eq]
    simp
  have hbalance : oneCount (mutateWithMask x M) + (S ∩ M).card =
      oneCount x + (Sᶜ ∩ M).card := by
    unfold oneCount
    rw [← hcard (S ∩ M), ← hcard (Sᶜ ∩ M),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ M <;> cases hxj : x j <;>
      simp [S, oneCoordinateSet, mutateWithMask, hj, hxj, flipBit, bitValue]
  have hselected := minOneMax_selected_count x M
  have hle : oneCount
      (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) ≤ oneCount x := by
    rw [hselected]
    exact min_le_left _ _
  have hdiff : oneCount x - oneCount
      (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) =
        (S ∩ M).card - (Sᶜ ∩ M).card := by omega
  rw [← Nat.cast_sub hle, hdiff]

/-- Journal Lemma6.7 for the actual independent-bit elitist OneMax kernel,
in the source minimization convention. Every accepted multibit improvement
is included; no algorithm-specific drift assumption is supplied. -/
theorem minOneMax_expectedProgress_le_witt {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (x : BitString n) :
    0 ≤ (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        ((oneCount x : ℝ) - (oneCount y : ℝ))) ∧
    (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        ((oneCount x : ℝ) - (oneCount y : ℝ))) ≤
      (oneCount x : ℝ) * p *
        (1 - p + (oneCount x : ℝ) * p ^ 2 / (1 - p)) ^ (n - oneCount x) := by
  classical
  have hmask :
      (∑ y : BitString n,
        onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
          ((oneCount x : ℝ) - (oneCount y : ℝ))) =
      ∑ M : MutationMask n, mutationMaskWeight p M *
        ((((oneCoordinateSet x ∩ M).card - ((oneCoordinateSet x)ᶜ ∩ M).card : ℕ)) : ℝ) := by
    change (∑ y : BitString n,
      pushforwardWeight (mutationMaskWeight p)
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x) y *
          ((oneCount x : ℝ) - (oneCount y : ℝ))) = _
    rw [pushforwardWeight_expectation]
    apply Finset.sum_congr rfl
    intro M _
    rw [minOneMax_maskProgress_eq_subsetLoss]
  rw [hmask]
  constructor
  · apply Finset.sum_nonneg
    intro M _
    exact mul_nonneg (mutationMaskWeight_nonneg hp0.le hp1.le M) (Nat.cast_nonneg _)
  · have hstrong := independentBitMask_subsetProgress_le hp0.le hp1.le (oneCoordinateSet x)
    have hcomp : ((oneCoordinateSet x)ᶜ).card = n - oneCount x := by
      simp [Finset.card_compl, oneCoordinateSet_card]
    rw [oneCoordinateSet_card, hcomp] at hstrong
    have hq : 0 < 1 - p := sub_pos.mpr hp1
    have hq1 : 1 - p ≤ 1 := by linarith
    have hnum : 0 ≤ (oneCount x : ℝ) * p ^ 2 := by positivity
    have hdiv : (oneCount x : ℝ) * p ^ 2 ≤
        (oneCount x : ℝ) * p ^ 2 / (1 - p) := by
      apply (le_div_iff₀ hq).2
      have hh := mul_nonneg hnum (sub_nonneg.mpr hq1)
      nlinarith only [hh]
    have hb0 : 0 ≤ 1 - p + (oneCount x : ℝ) * p ^ 2 := by positivity
    have hb : 1 - p + (oneCount x : ℝ) * p ^ 2 ≤
        1 - p + (oneCount x : ℝ) * p ^ 2 / (1 - p) := add_le_add le_rfl hdiv
    exact hstrong.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb0 hb (n - oneCount x))
      (mul_nonneg (Nat.cast_nonneg _) hp0.le))

end ECRuntime
