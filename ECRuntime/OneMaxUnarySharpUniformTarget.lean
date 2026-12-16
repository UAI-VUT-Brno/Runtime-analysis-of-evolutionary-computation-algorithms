import ECRuntime.OneMaxUnaryUniformFixedTarget
import ECRuntime.RandomInitialStakeEvenSharpCorrection
import ECRuntime.RandomInitialStakeScaledBinomialCorrectionLimit

open scoped BigOperators ENNReal
open Filter
namespace ECRuntime

/-! The source-range target correction vanishes on the harmonic `1/n` scale.
The actual even-dimensional sharp runtime bound retains ENNReal throughout.
Odd half-harmonic conventions and initialization counting remain separate. -/

/-- In the source target range the actual correction, multiplied by dimension,
is nonnegative and bounded by the inverse sixth power of dimension. -/
theorem binomialHarmonicUpperTargetCorrection_scaled_bound
    (n k : ℕ) (hn : 0 < n)
    (hsource : (n : ℝ) / 2 + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ)) :
    0 ≤ (n : ℝ) * binomialHarmonicUpperTargetCorrection n k ∧
      (n : ℝ) * binomialHarmonicUpperTargetCorrection n k ≤ 1 / (n : ℝ) ^ 6 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnOne
  have hcenter : (n : ℝ) / 2 ≤ (k : ℝ) := by
    have hs := Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))
    linarith
  obtain ⟨hE0, hE⟩ := binomialHarmonicUpperTargetCorrection_bounds n k hn hcenter
  let a : ℝ := (k : ℝ) - (n : ℝ) / 2
  have ha : 0 ≤ a := sub_nonneg.mpr hcenter
  have hgap : 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ a := by
    dsimp only [a]
    linarith
  have hsquare : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 =
      (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (mul_nonneg hnR.le hlog)
  have hproduct : 0 ≤
      (a - 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) *
      (a + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
    mul_nonneg (sub_nonneg.mpr hgap)
      (add_nonneg ha (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have haSquare : 4 * ((n : ℝ) * Real.log (n : ℝ)) ≤ a ^ 2 := by
    nlinarith [hproduct, hsquare]
  have hexponent : -2 * a ^ 2 / (n : ℝ) ≤ -8 * Real.log (n : ℝ) := by
    apply (div_le_iff₀ hnR).2
    nlinarith [haSquare]
  have hexpPower : Real.exp ((8 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ 8 := by
    simpa only [Real.exp_log hnR, Nat.cast_ofNat] using Real.exp_nat_mul (Real.log (n : ℝ)) 8
  have hexpValue : Real.exp (-8 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 8 := by
    calc
      Real.exp (-8 * Real.log (n : ℝ)) =
          (Real.exp ((8 : ℝ) * Real.log (n : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      _ = ((n : ℝ) ^ 8)⁻¹ := by rw [hexpPower]
      _ = 1 / (n : ℝ) ^ 8 := by rw [one_div]
  have hEPolynomial : binomialHarmonicUpperTargetCorrection n k ≤
      harmonicReal n / (n : ℝ) ^ 8 := by
    calc
      binomialHarmonicUpperTargetCorrection n k ≤
          harmonicReal n * Real.exp (-2 * a ^ 2 / (n : ℝ)) := by simpa only [a] using hE
      _ ≤ harmonicReal n * Real.exp (-8 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (harmonicReal_nonneg n)
      _ = harmonicReal n / (n : ℝ) ^ 8 := by rw [hexpValue]; ring
  have hHarmonic : harmonicReal n ≤ (n : ℝ) := by
    have hH : harmonicReal n ≤ 1 + Real.log (n : ℝ) := by
      simpa only [harmonicReal] using harmonic_le_one_add_log n
    have hL := Real.log_le_sub_one_of_pos hnR
    linarith
  constructor
  · exact mul_nonneg hnR.le hE0
  · calc
      (n : ℝ) * binomialHarmonicUpperTargetCorrection n k ≤
          (n : ℝ) * (harmonicReal n / (n : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left hEPolynomial hnR.le
      _ ≤ (n : ℝ) * ((n : ℝ) / (n : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hHarmonic (by positivity)) hnR.le
      _ = 1 / (n : ℝ) ^ 6 := by
        field_simp [ne_of_gt hnR]

/-- The actual target correction vanishes on the required `1/n` scale for
every target sequence eventually satisfying the source restriction. -/
theorem binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero
    (k : ℕ → ℕ) (hsource : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (k n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * binomialHarmonicUpperTargetCorrection n (k n))
      atTop (nhds (0 : ℝ)) := by
  have hbounds : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) * binomialHarmonicUpperTargetCorrection n (k n) ∧
      (n : ℝ) * binomialHarmonicUpperTargetCorrection n (k n) ≤ 1 / (n : ℝ) ^ 6 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hsource] with n hn hk
    exact binomialHarmonicUpperTargetCorrection_scaled_bound n (k n) (by omega) hk
  apply squeeze_zero'
  · exact hbounds.mono (fun _ h => h.1)
  · exact hbounds.mono (fun _ h => h.2)
  · simpa [one_div, inv_pow] using
      (show Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds (0 : ℝ)) from
        tendsto_one_div_atTop_nhds_zero_nat).pow 6

/-- Pure binomial harmonic means have the verified even sharp center. -/
private theorem binomialHarmonicAverage_even_centered_tendsto :
    Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) *
      ((∑ d ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) d : ℝ) * harmonicReal d) /
        (2 : ℝ) ^ (2 * m) - harmonicReal m)) atTop (nhds (-(1 / 2 : ℝ))) := by
  have hDouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
    apply tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall (fun m : ℕ => (show m ≤ 2 * m by omega))) tendsto_id
  have hsum : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) *
      (harmonicReal (2 * m) - harmonicReal m - Real.log 2) + ((2 * m : ℕ) : ℝ) *
      (Real.log 2 - (Finset.Icc 1 (2 * m)).sum
        (fun j => (1 : ℝ) / ((j : ℝ) * (2 : ℝ) ^ j))))
      atTop (nhds (-(1 / 2 : ℝ))) := by
    simpa only [Function.comp_def, add_zero] using
      (proposed_randomInitialStake_evenSharpHalfHarmonicCorrection.add
        (proposed_randomInitialStake_scaledBinomialCorrection_tendsto_zero.comp hDouble))
  apply hsum.congr'
  filter_upwards [] with m
  rw [proposed_binomialHarmonicAverage_closedForm]
  ring

namespace StaticUnaryUnbiasedMutation

/-- The sharp even-dimensional source-range bound holds for the actual uniform
ENNReal runtime mean, eventually uniformly in the law and eligible target.
No odd half-harmonic convention is chosen. -/
theorem oneMaxUnary_uniformFixedTarget_even_eventual_upper
    (eps : ℝ) (heps : 0 < eps) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ law : StaticUnaryUnbiasedMutation (2 * m),
      0 < law.oneBitMass → ∀ k : ℕ, k ≤ 2 * m →
        ((2 * m : ℕ) : ℝ) / 2 + 2 * Real.sqrt
          (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ≤ (k : ℝ) →
        ((2 : ENNReal) ^ (2 * m))⁻¹ * (∑ x : BitString (2 * m),
          runtimeSup (law.transition oneMaxReal)
            ({y : BitString (2 * m) | k ≤ oneMax y} : Set (BitString (2 * m))) x) ≤
          ENNReal.ofReal ((((2 * m : ℕ) : ℝ) / law.oneBitMass) *
            (harmonicReal m - harmonicReal (2 * m - k) -
              (1 / 2 - eps) / ((2 * m : ℕ) : ℝ))) := by
  have hDouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
    apply tendsto_atTop_mono' atTop
      (Filter.Eventually.of_forall (fun m : ℕ => (show m ≤ 2 * m by omega))) tendsto_id
  have hbaseSmall : ∀ᶠ m : ℕ in atTop, ((2 * m : ℕ) : ℝ) *
      ((∑ d ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) d : ℝ) * harmonicReal d) /
        (2 : ℝ) ^ (2 * m) - harmonicReal m) < -(1 / 2 : ℝ) + eps / 2 :=
    binomialHarmonicAverage_even_centered_tendsto.eventually (Iio_mem_nhds (by linarith))
  have hinverse : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 6) atTop (nhds (0 : ℝ)) := by
    simpa [one_div, inv_pow] using
      (show Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds (0 : ℝ)) from
        tendsto_one_div_atTop_nhds_zero_nat).pow 6
  have htailSmall : ∀ᶠ m : ℕ in atTop, 1 / (((2 * m : ℕ) : ℝ) ^ 6) < eps / 2 :=
    (hinverse.comp hDouble).eventually (Iio_mem_nhds (by linarith))
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ ((2 * m : ℕ) : ℝ) *
      ((∑ d ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) d : ℝ) * harmonicReal d) /
        (2 : ℝ) ^ (2 * m) - harmonicReal m) < -(1 / 2 : ℝ) + eps / 2 ∧
      1 / (((2 * m : ℕ) : ℝ) ^ 6) < eps / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hbaseSmall, htailSmall] with m hm hb ht
    exact ⟨hm, hb, ht⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hgood
  refine ⟨M, ?_⟩
  intro m hm law hp k hk hsource
  obtain ⟨hmOne, hbase, htail⟩ := hM m hm
  have hn : 0 < 2 * m := by omega
  have hnR : 0 < ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
  have htailBound := binomialHarmonicUpperTargetCorrection_scaled_bound (2 * m) k hn hsource
  have hscaled : ((2 * m : ℕ) : ℝ) *
      ((∑ d ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) d : ℝ) * harmonicReal d) /
        (2 : ℝ) ^ (2 * m) - harmonicReal m +
          binomialHarmonicUpperTargetCorrection (2 * m) k) < -(1 / 2 : ℝ) + eps := by
    nlinarith [htailBound.2]
  have herror : (∑ d ∈ Finset.range (2 * m + 1),
      (Nat.choose (2 * m) d : ℝ) * harmonicReal d) / (2 : ℝ) ^ (2 * m) -
      harmonicReal m + binomialHarmonicUpperTargetCorrection (2 * m) k ≤
        (-(1 / 2 : ℝ) + eps) / ((2 * m : ℕ) : ℝ) := by
    apply (le_div_iff₀ hnR).2
    nlinarith [hscaled]
  have hsign : (-(1 / 2 : ℝ) + eps) / ((2 * m : ℕ) : ℝ) =
      -((1 / 2 - eps) / ((2 * m : ℕ) : ℝ)) := by ring
  have hscalar : (∑ d ∈ Finset.range (2 * m + 1),
      (Nat.choose (2 * m) d : ℝ) * harmonicReal d) / (2 : ℝ) ^ (2 * m) -
      harmonicReal (2 * m - k) + binomialHarmonicUpperTargetCorrection (2 * m) k ≤
        harmonicReal m - harmonicReal (2 * m - k) - (1 / 2 - eps) / ((2 * m : ℕ) : ℝ) := by
    rw [hsign] at herror
    linarith
  exact (law.oneMaxUnary_uniformFixedTarget_runtimeMean_le hn hp k hk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscalar
      (div_nonneg (Nat.cast_nonneg _) hp.le)))

end StaticUnaryUnbiasedMutation
end ECRuntime
