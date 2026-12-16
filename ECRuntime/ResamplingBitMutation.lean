import ECRuntime.LeadingOnesUnaryOccupation

open scoped BigOperators ENNReal
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07: the source's independent-bit mutation conditioned on a nonempty
mask, with actual normalization, exit hazard and fixed-target runtime. -/

private theorem resampling_denominator_pos
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 1 - (1 - p) ^ n := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq1 : 1 - p < 1 := by linarith
  exact sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hn))

private theorem resampling_nonemptyMask_sum {n : ℕ} (p : ℝ) :
    (∑ M : MutationMask n, if M.card = 0 then 0 else mutationMaskWeight p M) =
      1 - (1 - p) ^ n := by
  classical
  have hpart :
      (∑ M : MutationMask n, if M.card = 0 then 0 else mutationMaskWeight p M) +
          mutationMaskWeight p (∅ : MutationMask n) =
        ∑ M : MutationMask n, mutationMaskWeight p M := by
    calc
      _ = ∑ M : MutationMask n,
          ((if M.card = 0 then 0 else mutationMaskWeight p M) +
            (if M = ∅ then mutationMaskWeight p (∅ : MutationMask n) else 0)) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro M _
        by_cases hM : M = ∅
        · subst M
          simp
        · have hc : M.card ≠ 0 := fun h => hM (Finset.card_eq_zero.mp h)
          simp [hM, hc]
  rw [mutationMaskWeight_sum] at hpart
  have hemp : mutationMaskWeight p (∅ : MutationMask n) = (1 - p) ^ n := by
    simp [mutationMaskWeight]
  rw [hemp] at hpart
  linarith

/-- Independent-bit mutation conditioned on producing a nonempty mask.
Discarded empty draws do not become algorithm iterations or fitness queries. -/
noncomputable def resamplingBitLaw {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) : StaticUnaryUnbiasedMutation n := by
  classical
  have hD : 0 < 1 - (1 - p) ^ n := resampling_denominator_pos hn hp0 hp1
  refine
    { weight := fun M => (if M.card = 0 then 0 else mutationMaskWeight p M) /
        (1 - (1 - p) ^ n)
      weight_nonneg := ?_
      weight_sum := ?_
      card_invariant := ?_ }
  · intro M
    apply div_nonneg _ hD.le
    split_ifs
    · exact le_rfl
    · exact mutationMaskWeight_nonneg hp0.le hp1.le M
  · rw [← Finset.sum_div, resampling_nonemptyMask_sum]
    exact div_self (ne_of_gt hD)
  · intro M₁ M₂ hc
    simp only [hc, mutationMaskWeight]

/-- Actual total singleton mass of the conditioned mutation law. -/
theorem resamplingBitLaw_oneBitMass {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (resamplingBitLaw hn p hp0 hp1).oneBitMass =
      ((n : ℝ) * (p * (1 - p) ^ (n - 1))) / (1 - (1 - p) ^ n) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  rw [(resamplingBitLaw hn p hp0 hp1).oneBitMass_eq_n_mul_singleton i]
  simp [resamplingBitLaw, mutationMaskWeight_singleton, mul_div_assoc]

/-- The actual first-zero hazard divides by the nonempty-mask probability. -/
theorem resamplingBitLaw_lowestMaskEvent_mass {n : ℕ} (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) :
    (resamplingBitLaw hn p hp0 hp1).maskEventMass (lowestMaskEvent i) =
      (p * (1 - p) ^ i.val) / (1 - (1 - p) ^ n) := by
  classical
  calc
    (resamplingBitLaw hn p hp0 hp1).maskEventMass (lowestMaskEvent i) =
        (independentBitLaw p hp0.le hp1.le).maskEventMass (lowestMaskEvent i) /
          (1 - (1 - p) ^ n) := by
      change (∑ M ∈ lowestMaskEvent i,
          (if M.card = 0 then 0 else mutationMaskWeight p M) / (1 - (1 - p) ^ n)) =
        (∑ M ∈ lowestMaskEvent i, mutationMaskWeight p M) / (1 - (1 - p) ^ n)
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro M hM
      have hc : M.card ≠ 0 :=
        Finset.card_ne_zero_of_mem (lowestMaskEvent_supports_pivot i M hM)
      simp [hc]
    _ = _ := by rw [independentBitLaw_lowestMaskEvent_mass]

/-- Actual uniform-start fixed-target runtime of resampling mutation.
The nonempty-mask normalizer multiplies runtime contributions, rather than hazards. -/
theorem resamplingBitLaw_uniformFixedTarget_runtimeMean_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : k ≤ n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n, runtimeSup
          ((resamplingBitLaw hn p hp0 hp1).transition leadingOnesReal)
          {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal (∑ i : Fin k,
        (1 - (1 - p) ^ n) / (2 * p * (1 - p) ^ i.val)) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmass : 0 < (resamplingBitLaw hn p hp0 hp1).oneBitMass := by
    rw [resamplingBitLaw_oneBitMass]
    exact div_pos (mul_pos hnR (mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)))
      (resampling_denominator_pos hn hp0 hp1)
  calc
    _ = ENNReal.ofReal (∑ i : Fin k,
        1 / (2 * (resamplingBitLaw hn p hp0 hp1).maskEventMass
          (lowestMaskEvent (i.castLE hk)))) :=
      leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
        (resamplingBitLaw hn p hp0 hp1) k hk (Or.inr hmass)
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [resamplingBitLaw_lowestMaskEvent_mass]
      simp only [Fin.val_castLE, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

end StaticUnaryUnbiasedMutation
end ECRuntime
