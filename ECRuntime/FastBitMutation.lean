import ECRuntime.LeadingOnesUnaryOccupation

open scoped BigOperators ENNReal
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07: the finite fast mixture follows the section3 sampling definition.
Its normalizer has the same floor-half support, correcting T4's C_n mismatch. -/

/-- Normalizer on the source definition's integer sampling support. -/
noncomputable def fastBitNormalizer (n : ℕ) (β : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (n / 2), (a : ℝ) ^ (-β)

private theorem fastBitNormalizer_pos {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    0 < fastBitNormalizer n β := by
  have h1 : 1 ∈ Finset.Icc 1 (n / 2) := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact le_rfl
    · omega
  unfold fastBitNormalizer
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1) (-β))
    (by simpa only [Nat.cast_one] using
      (Finset.single_le_sum (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) (-β)) h1))

private theorem fastBit_rate_bounds {n a : ℕ} (hn : 2 ≤ n)
    (ha : a ∈ Finset.Icc 1 (n / 2)) :
    0 < (a : ℝ) / (n : ℝ) ∧ (a : ℝ) / (n : ℝ) < 1 := by
  obtain ⟨ha1, haHalf⟩ := Finset.mem_Icc.mp ha
  have hnNat : 0 < n := by omega
  have haNat : 0 < a := by omega
  have hanNat : a < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have haR : 0 < (a : ℝ) := by exact_mod_cast haNat
  have hanR : (a : ℝ) < (n : ℝ) := by exact_mod_cast hanNat
  exact ⟨div_pos haR hnR, (div_lt_one hnR).2 hanR⟩

/-- Actual finite fast mixture. The source's β>1 family is a specialization;
finite normalization and the exact runtime hold for every real β. -/
noncomputable def fastBitLaw {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    StaticUnaryUnbiasedMutation n := by
  classical
  have hC : 0 < fastBitNormalizer n β := fastBitNormalizer_pos hn β
  refine
    { weight := fun M => (∑ a ∈ Finset.Icc 1 (n / 2),
        (a : ℝ) ^ (-β) * mutationMaskWeight ((a : ℝ) / (n : ℝ)) M) / fastBitNormalizer n β
      weight_nonneg := ?_
      weight_sum := ?_
      card_invariant := ?_ }
  · intro M
    apply div_nonneg _ hC.le
    apply Finset.sum_nonneg
    intro a ha
    have hr := fastBit_rate_bounds hn ha
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) (-β))
      (mutationMaskWeight_nonneg hr.1.le hr.2.le M)
  · rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mutationMaskWeight_sum, mul_one]
    exact div_self (ne_of_gt hC)
  · intro A B hc
    apply congrArg (fun r : ℝ => r / fastBitNormalizer n β)
    apply Finset.sum_congr rfl
    intro a _
    simp only [mutationMaskWeight, hc]

/-- The sampled strength a=1 gives positive actual singleton mass. -/
theorem fastBitLaw_oneBitMass_pos {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    0 < (fastBitLaw hn β).oneBitMass := by
  classical
  have hnNat : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnNat
  let i : Fin n := ⟨0, hnNat⟩
  have h1 : 1 ∈ Finset.Icc 1 (n / 2) := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact le_rfl
    · omega
  have hr := fastBit_rate_bounds hn h1
  simp only [Nat.cast_one] at hr
  have hterm : 0 < (1 : ℝ) ^ (-β) * mutationMaskWeight (1 / (n : ℝ)) ({i} : MutationMask n) := by
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1) (-β))
    rw [mutationMaskWeight_singleton]
    exact mul_pos hr.1 (pow_pos (sub_pos.mpr hr.2) _)
  have hsum : 0 < ∑ a ∈ Finset.Icc 1 (n / 2),
      (a : ℝ) ^ (-β) * mutationMaskWeight ((a : ℝ) / (n : ℝ)) ({i} : MutationMask n) := by
    apply lt_of_lt_of_le hterm
    simpa only [Nat.cast_one] using (Finset.single_le_sum (f := fun a : ℕ =>
      (a : ℝ) ^ (-β) * mutationMaskWeight ((a : ℝ) / (n : ℝ)) ({i} : MutationMask n)) (fun a ha => by
      have hra := fastBit_rate_bounds hn ha
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) (-β))
        (mutationMaskWeight_nonneg hra.1.le hra.2.le _)) h1)
  have hweight : 0 < (fastBitLaw hn β).weight ({i} : MutationMask n) := by
    change 0 < (∑ a ∈ Finset.Icc 1 (n / 2),
      (a : ℝ) ^ (-β) * mutationMaskWeight ((a : ℝ) / (n : ℝ)) ({i} : MutationMask n)) /
        fastBitNormalizer n β
    exact div_pos hsum (fastBitNormalizer_pos hn β)
  rw [(fastBitLaw hn β).oneBitMass_eq_n_mul_singleton i]
  exact mul_pos hnR hweight

/-- Actual first-zero hazard normalized over exactly the sampled support. -/
theorem fastBitLaw_lowestMaskEvent_mass {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (i : Fin n) :
    (fastBitLaw hn β).maskEventMass (lowestMaskEvent i) =
      (∑ a ∈ Finset.Icc 1 (n / 2), (a : ℝ) ^ (-β) * ((a : ℝ) / (n : ℝ)) *
        (1 - (a : ℝ) / (n : ℝ)) ^ i.val) / fastBitNormalizer n β := by
  classical
  change (∑ M ∈ lowestMaskEvent i, (∑ a ∈ Finset.Icc 1 (n / 2),
      (a : ℝ) ^ (-β) * mutationMaskWeight ((a : ℝ) / (n : ℝ)) M) / fastBitNormalizer n β) = _
  rw [← Finset.sum_div, Finset.sum_comm]
  apply congrArg (fun r : ℝ => r / fastBitNormalizer n β)
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum]
  have hr := fastBit_rate_bounds hn ha
  have h := independentBitLaw_lowestMaskEvent_mass ((a : ℝ) / (n : ℝ)) hr.1.le hr.2.le i
  change (∑ M ∈ lowestMaskEvent i, mutationMaskWeight ((a : ℝ) / (n : ℝ)) M) =
    ((a : ℝ) / (n : ℝ)) * (1 - (a : ℝ) / (n : ℝ)) ^ i.val at h
  rw [h]
  ring

/-- Actual fast-operator uniform target runtime in mutation iterations.
The normalizer follows the sampling definition, not the inconsistent C_n in T4. -/
theorem fastBitLaw_uniformFixedTarget_runtimeMean_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (hn : 2 ≤ n) (β : ℝ) (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n, runtimeSup ((fastBitLaw hn β).transition leadingOnesReal)
          {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal (∑ i : Fin k, fastBitNormalizer n β /
        (2 * (∑ a ∈ Finset.Icc 1 (n / 2), (a : ℝ) ^ (-β) * ((a : ℝ) / (n : ℝ)) *
          (1 - (a : ℝ) / (n : ℝ)) ^ i.val))) := by
  classical
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (fastBitLaw hn β) k hk (Or.inr (fastBitLaw_oneBitMass_pos hn β))
  calc
    _ = ENNReal.ofReal (∑ i : Fin k,
        1 / (2 * (fastBitLaw hn β).maskEventMass (lowestMaskEvent (i.castLE hk)))) := h
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [fastBitLaw_lowestMaskEvent_mass]
      simp only [Fin.val_castLE, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

end StaticUnaryUnbiasedMutation
end ECRuntime
