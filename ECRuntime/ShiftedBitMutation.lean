import ECRuntime.ResamplingBitMutation

open scoped BigOperators ENNReal
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07: preserve nonempty bit mutations and redirect empty-draw mass to
uniform singleton mutation. Maskwise equality identifies the source operator. -/

private theorem shifted_nonempty_mass_pos {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < 1 - (1 - p) ^ n := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq1 : 1 - p < 1 := by linarith
  exact sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hn))

/-- Preserve every nonempty independent-bit draw; replace the empty
draw by an independently chosen uniform singleton mask. -/
noncomputable def shiftedBitLaw {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) : StaticUnaryUnbiasedMutation n := by
  classical
  let R := resamplingBitLaw hn p hp0 hp1
  let U := uniformOneBitLaw hn
  have hD : 0 ≤ 1 - (1 - p) ^ n := (shifted_nonempty_mass_pos hn hp0 hp1).le
  have he : 0 ≤ (1 - p) ^ n := pow_nonneg (sub_nonneg.mpr hp1.le) _
  refine
    { weight := fun M => (1 - (1 - p) ^ n) * R.weight M + (1 - p) ^ n * U.weight M
      weight_nonneg := ?_
      weight_sum := ?_
      card_invariant := ?_ }
  · intro M
    exact add_nonneg (mul_nonneg hD (R.weight_nonneg M)) (mul_nonneg he (U.weight_nonneg M))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, R.weight_sum, U.weight_sum]
    ring
  · intro A B h
    rw [R.card_invariant h, U.card_invariant h]

/-- Maskwise agreement with the published operation of shifting zero strength to one. -/
private theorem shiftedBitLaw_weight_eq {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (M : MutationMask n) :
    (shiftedBitLaw hn p hp0 hp1).weight M =
      (if M.card = 0 then 0 else mutationMaskWeight p M) +
        (if M.card = 1 then (1 - p) ^ n / (n : ℝ) else 0) := by
  classical
  have hD : 1 - (1 - p) ^ n ≠ 0 := ne_of_gt (shifted_nonempty_mass_pos hn hp0 hp1)
  change (1 - (1 - p) ^ n) *
      ((if M.card = 0 then 0 else mutationMaskWeight p M) / (1 - (1 - p) ^ n)) +
      (1 - p) ^ n * (uniformOneBitLaw hn).weight M = _
  rw [mul_div_cancel₀ _ hD]
  simp [uniformOneBitLaw, mul_ite, div_eq_mul_inv]

/-- Singleton mass includes original singleton draws and all former empty-mask mass. -/
theorem shiftedBitLaw_oneBitMass {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (shiftedBitLaw hn p hp0 hp1).oneBitMass =
      (n : ℝ) * (p * (1 - p) ^ (n - 1)) + (1 - p) ^ n := by
  classical
  let i : Fin n := ⟨0, hn⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [(shiftedBitLaw hn p hp0 hp1).oneBitMass_eq_n_mul_singleton i, shiftedBitLaw_weight_eq]
  simp only [Finset.card_singleton, one_ne_zero, if_false, if_true, mutationMaskWeight_singleton]
  rw [mul_add, mul_div_cancel₀ _ hn0]

/-- Exact actual first-zero hazard for shifted mutation. -/
theorem shiftedBitLaw_lowestMaskEvent_mass {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) :
    (shiftedBitLaw hn p hp0 hp1).maskEventMass (lowestMaskEvent i) =
      p * (1 - p) ^ i.val + (1 - p) ^ n / (n : ℝ) := by
  classical
  have hD : 1 - (1 - p) ^ n ≠ 0 := ne_of_gt (shifted_nonempty_mass_pos hn hp0 hp1)
  change (∑ M ∈ lowestMaskEvent i,
      ((1 - (1 - p) ^ n) * (resamplingBitLaw hn p hp0 hp1).weight M +
        (1 - p) ^ n * (uniformOneBitLaw hn).weight M)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change (1 - (1 - p) ^ n) * (resamplingBitLaw hn p hp0 hp1).maskEventMass (lowestMaskEvent i) +
    (1 - p) ^ n * (uniformOneBitLaw hn).maskEventMass (lowestMaskEvent i) = _
  rw [resamplingBitLaw_lowestMaskEvent_mass, uniformOneBitLaw_lowestMaskEvent_mass, mul_div_cancel₀ _ hD]
  ring

/-- Actual uniform-start fixed-target runtime for shifted mutation, in mutation iterations. -/
theorem shiftedBitLaw_uniformFixedTarget_runtimeMean_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n, runtimeSup ((shiftedBitLaw hn p hp0 hp1).transition leadingOnesReal)
          {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal (∑ i : Fin k,
        1 / (2 * (p * (1 - p) ^ i.val + (1 - p) ^ n / (n : ℝ)))) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hmass : 0 < (shiftedBitLaw hn p hp0 hp1).oneBitMass := by
    rw [shiftedBitLaw_oneBitMass]
    exact add_pos (mul_pos hnR (mul_pos hp0 (pow_pos hq _))) (pow_pos hq _)
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (shiftedBitLaw hn p hp0 hp1) k hk (Or.inr hmass)
  simpa only [shiftedBitLaw_lowestMaskEvent_mass, Fin.val_castLE] using h

end StaticUnaryUnbiasedMutation
end ECRuntime
