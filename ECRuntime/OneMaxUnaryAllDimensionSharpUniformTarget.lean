import ECRuntime.OneMaxUnarySharpUniformTarget
import ECRuntime.RLSAllDimensionPaperSharpCentered

open scoped BigOperators ENNReal
open Filter
namespace ECRuntime

/-! All-dimension sharp OneMax bounds with an explicit arithmetic mean of
floor/ceiling harmonic centers. P07 v3 does not specify its odd half-index
convention. The evaluation bound explicitly includes one initial query. -/

/-- Extract the pure centered binomial limit from the verified P02 result
and its exact finite mean identity; no convergence assumption is introduced. -/
private theorem binomialHarmonicAverage_explicitHalf_centered_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) / (2 : ℝ) ^ n -
        (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2))
      atTop (nhds (-(1 / 2 : ℝ))) := by
  have hf : ∀ n : ℕ, CandidateCoordinateStrictMonotonicity (oneMaxReal (n := n)) := by
    intro n x i hi
    change (oneMax x : ℝ) < (oneMax (mutateWithMask x ({i} : MutationMask n)) : ℝ)
    exact_mod_cast oneMax_single_zero_flip_improves x i hi
  have hlim := proposed_strictMonotoneRLS_allDimensionPaperSharpCentered
    (fun n => oneMaxReal (n := n)) hf
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := by omega
  simp only [dif_pos hnpos]
  rw [proposed_strictMonotoneRLS_uniformInitial_runtimeFiniteCorrection
    hnpos (oneMaxReal (n := n)) (hf n), proposed_binomialHarmonicAverage_closedForm]
  ring

namespace StaticUnaryUnbiasedMutation

/-- Actual uniform-start mutation mean has the sharp correction about the
explicit floor/ceiling center, eventually uniformly in law and target. -/
theorem oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ law : StaticUnaryUnbiasedMutation n,
      0 < law.oneBitMass → ∀ k : ℕ, k ≤ n →
        (n : ℝ) / 2 + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ) →
        ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
          runtimeSup (law.transition oneMaxReal)
            ({y : BitString n | k ≤ oneMax y} : Set (BitString n)) x) ≤
          ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
            ((harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2 -
              harmonicReal (n - k) - (1 / 2 - eps) / (n : ℝ))) := by
  have hbaseSmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) *
      ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) / (2 : ℝ) ^ n -
        (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2) <
        -(1 / 2 : ℝ) + eps / 2 :=
    binomialHarmonicAverage_explicitHalf_centered_tendsto.eventually (Iio_mem_nhds (by linarith))
  have hinverse : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 6) atTop (nhds (0 : ℝ)) := by
    simpa [one_div, inv_pow] using
      (show Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds (0 : ℝ)) from
        tendsto_one_div_atTop_nhds_zero_nat).pow 6
  have htailSmall : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ 6 < eps / 2 :=
    hinverse.eventually (Iio_mem_nhds (by linarith))
  have hgood : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ) *
      ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) / (2 : ℝ) ^ n -
        (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2) <
        -(1 / 2 : ℝ) + eps / 2 ∧ 1 / (n : ℝ) ^ 6 < eps / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hbaseSmall, htailSmall] with n hn hb ht
    exact ⟨hn, hb, ht⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hgood
  refine ⟨N, ?_⟩
  intro n hn law hp k hk hsource
  obtain ⟨hnOne, hbase, htail⟩ := hN n hn
  have hnpos : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have htailBound := binomialHarmonicUpperTargetCorrection_scaled_bound n k hnpos hsource
  have hscaled : (n : ℝ) *
      ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) / (2 : ℝ) ^ n -
        (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2 +
          binomialHarmonicUpperTargetCorrection n k) < -(1 / 2 : ℝ) + eps := by
    nlinarith [htailBound.2]
  have herror : (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) /
      (2 : ℝ) ^ n - (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2 +
      binomialHarmonicUpperTargetCorrection n k ≤ (-(1 / 2 : ℝ) + eps) / (n : ℝ) := by
    apply (le_div_iff₀ hnR).2
    nlinarith [hscaled]
  have hsign : (-(1 / 2 : ℝ) + eps) / (n : ℝ) = -((1 / 2 - eps) / (n : ℝ)) := by ring
  have hscalar : (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) /
      (2 : ℝ) ^ n - harmonicReal (n - k) + binomialHarmonicUpperTargetCorrection n k ≤
      (harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2 -
        harmonicReal (n - k) - (1 / 2 - eps) / (n : ℝ) := by
    rw [hsign] at herror
    linarith
  exact (law.oneMaxUnary_uniformFixedTarget_runtimeMean_le hnpos hp k hk).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hscalar (div_nonneg (Nat.cast_nonneg _) hp.le)))

/-- Count one initial fitness query explicitly, without an unproved rewrite
through `ofReal` when the real upper-bound expression might be negative. -/
theorem oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ law : StaticUnaryUnbiasedMutation n,
      0 < law.oneBitMass → ∀ k : ℕ, k ≤ n →
        (n : ℝ) / 2 + 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ) →
        (1 : ENNReal) + ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
          runtimeSup (law.transition oneMaxReal)
            ({y : BitString n | k ≤ oneMax y} : Set (BitString n)) x) ≤
          (1 : ENNReal) + ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
            ((harmonicReal (n / 2) + harmonicReal ((n + 1) / 2)) / 2 -
              harmonicReal (n - k) - (1 / 2 - eps) / (n : ℝ))) := by
  obtain ⟨N, hN⟩ := oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper eps heps
  refine ⟨N, ?_⟩
  intro n hn law hp k hk hsource
  exact add_le_add le_rfl (hN n hn law hp k hk hsource)

end StaticUnaryUnbiasedMutation
end ECRuntime
