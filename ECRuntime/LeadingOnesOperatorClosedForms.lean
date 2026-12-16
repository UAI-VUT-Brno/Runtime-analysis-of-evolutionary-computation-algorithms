import ECRuntime.ResamplingBitMutation

open scoped BigOperators ENNReal
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

private theorem leadingOnes_bit_levelSum_closedForm
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (∑ i : Fin k, 1 / (2 * (p * (1 - p) ^ i.val))) =
      (((1 - p) ^ (1 - (k : ℤ))) - (1 - p)) / (2 * p ^ 2) := by
  let q : ℝ := 1 - p
  change (∑ i : Fin k, 1 / (2 * (p * q ^ i.val))) =
    (q ^ (1 - (k : ℤ)) - q) / (2 * p ^ 2)
  have hq0 : q ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hq1 : q ≠ 1 := by dsimp [q]; linarith
  have hqsub : q - 1 = -p := by dsimp [q]; ring
  have hsum :
      (∑ i : Fin k, 1 / (2 * (p * q ^ i.val))) =
        (1 / (2 * p)) * ∑ j ∈ Finset.range k, q⁻¹ ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / (2 * (p * q ^ j))), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have hzpow : q ^ (1 - (k : ℤ)) = q * q⁻¹ ^ k := by
    rw [zpow_sub₀ hq0, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hsum, geom_sum_inv hq1 hq0 k, hqsub, hzpow]
  simp only [div_eq_mul_inv, inv_neg, mul_inv_rev, inv_pow]
  ring

/-- Actual RLS mean in the source scalar form, counting mutation iterations. -/
theorem leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm
    {n : ℕ} [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)]
    (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup ((uniformOneBitLaw hn).transition leadingOnesReal)
            {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal ((k : ℝ) * (n : ℝ) / 2) := by
  have hp : 0 < (uniformOneBitLaw hn).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (uniformOneBitLaw hn) k hk (Or.inr hp)
  simp_rw [uniformOneBitLaw_lowestMaskEvent_mass] at h
  refine h.trans (congrArg ENNReal.ofReal ?_)
  calc
    (∑ _i : Fin k, 1 / (2 * (1 / (n : ℝ)))) =
        (k : ℝ) * (1 / (2 * (1 / (n : ℝ)))) := by simp
    _ = (k : ℝ) * (n : ℝ) / 2 := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

/-- Actual standard-bit mean; the source exponent uses integer subtraction. -/
theorem leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm
    {n : ℕ} [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup (onePlusOneTransition p leadingOnesReal)
            {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal
        ((((1 - p) ^ (1 - (k : ℤ))) - (1 - p)) / (2 * p ^ 2)) := by
  have hp :
      k = 0 ∨ 0 < (independentBitLaw (n := n) p hp0.le hp1.le).oneBitMass := by
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have hn : 0 < n := by omega
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [independentBitLaw_oneBitMass]
      exact mul_pos hnR (mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _))
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (independentBitLaw (n := n) p hp0.le hp1.le) k hk hp
  simp_rw [independentBitLaw_lowestMaskEvent_mass] at h
  rw [independentBitLaw_transition_eq_onePlusOneTransition] at h
  exact h.trans (congrArg ENNReal.ofReal (leadingOnes_bit_levelSum_closedForm p hp0 hp1 k))

/-- Actual resampling mean with the nonempty-draw factor multiplying runtime. -/
theorem resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm
    {n : ℕ} [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)]
    (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup ((resamplingBitLaw hn p hp0 hp1).transition leadingOnesReal)
            {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal
        (((((1 - p) ^ (1 - (k : ℤ))) - (1 - p)) / (2 * p ^ 2)) *
          (1 - (1 - p) ^ n)) := by
  have h := resamplingBitLaw_uniformFixedTarget_runtimeMean_eq hn p hp0 hp1 k hk
  refine h.trans (congrArg ENNReal.ofReal ?_)
  calc
    (∑ i : Fin k, (1 - (1 - p) ^ n) / (2 * p * (1 - p) ^ i.val)) =
        (1 - (1 - p) ^ n) * ∑ i : Fin k, 1 / (2 * (p * (1 - p) ^ i.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [leadingOnes_bit_levelSum_closedForm p hp0 hp1 k]; ring

end StaticUnaryUnbiasedMutation
end ECRuntime
