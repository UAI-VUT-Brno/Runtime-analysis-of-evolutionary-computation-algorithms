import ECRuntime.OneMaxSourceHarmonicExcess
import ECRuntime.HistoryMutationSurvivalComparison

open scoped BigOperators
namespace ECRuntime

private noncomputable def sourceCappedHarmonic (a r d : ℕ) : ℝ :=
  harmonicReal (min d a) - harmonicReal (min d r)

private theorem sourceCappedHarmonic_eq_clamp {a r : ℕ} (hra : r ≤ a) (d : ℕ) :
    sourceCappedHarmonic a r d = harmonicReal (min a (max r d)) - harmonicReal r := by
  by_cases hdr : d ≤ r
  · have hda : d ≤ a := hdr.trans hra
    simp only [sourceCappedHarmonic, min_eq_left hda, min_eq_left hdr,
      max_eq_left hdr, min_eq_right hra, sub_self]
  · have hrd : r ≤ d := by omega
    simp only [sourceCappedHarmonic, min_eq_right hrd, max_eq_right hrd]
    rw [min_comm d a]

private theorem sourceCappedHarmonic_mono {a r : ℕ} (hra : r ≤ a) :
    Monotone (sourceCappedHarmonic a r) := by
  intro i j hij
  rw [sourceCappedHarmonic_eq_clamp hra i, sourceCappedHarmonic_eq_clamp hra j]
  exact sub_le_sub_right (harmonicReal_mono (min_le_min_left a (max_le_max_left r hij))) _

private theorem sourceCappedHarmonic_decrement_le {a r i j : ℕ} (hi : i ≤ a) (hji : j ≤ i) :
    sourceCappedHarmonic a r i - sourceCappedHarmonic a r j ≤ harmonicReal i - harmonicReal j := by
  have hj : j ≤ a := hji.trans hi
  have hlower := harmonicReal_mono (min_le_min_right r hji)
  simp only [sourceCappedHarmonic, min_eq_left hi, min_eq_left hj]
  linarith

private theorem sourceCappedHarmonic_min_parent {a r i : ℕ}
    (hra : r ≤ a) (hai : a ≤ i) (j : ℕ) :
    sourceCappedHarmonic a r (min i j) = sourceCappedHarmonic a r j := by
  by_cases hji : j ≤ i
  · rw [min_eq_right hji]
  · have hij : i ≤ j := by omega
    have haj : a ≤ j := hai.trans hij
    simp only [sourceCappedHarmonic, min_eq_left hij, min_eq_right hai,
      min_eq_right (hra.trans hai), min_eq_right haj, min_eq_right (hra.trans haj)]

private theorem minOneMax_countTest_decrement_eq_masks {n : ℕ}
    (p : ℝ) (V : ℕ → ℝ) (x : BitString n) :
    (∑ y : BitString n, onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
      (V (oneCount x) - V (oneCount y))) =
    ∑ M : MutationMask n, mutationMaskWeight p M *
      (V (oneCount x) - V (min (oneCount x) (oneCount (mutateWithMask x M)))) := by
  classical
  change (∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
    (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x) y *
      (V (oneCount x) - V (oneCount y))) = _
  rw [pushforwardWeight_expectation]
  simp_rw [minOneMax_selected_count]

private theorem sourceCappedHarmonic_drift_eq_raw {n a r : ℕ}
    (p : ℝ) (hra : r ≤ a) (x : BitString n) (hax : a ≤ oneCount x) :
    (∑ y : BitString n, onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
      (sourceCappedHarmonic a r (oneCount x) - sourceCappedHarmonic a r (oneCount y))) =
    harmonicReal a - harmonicReal r - ∑ M : MutationMask n, mutationMaskWeight p M *
      sourceCappedHarmonic a r (oneCount (mutateWithMask x M)) := by
  rw [minOneMax_countTest_decrement_eq_masks]
  simp_rw [sourceCappedHarmonic_min_parent hra hax, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mutationMaskWeight_sum, one_mul]
  simp only [sourceCappedHarmonic, min_eq_right hax, min_eq_right (hra.trans hax)]

/-- Global actual drift of the source harmonic potential capped above its
threshold and below the finite target. Actual offspring CDF order handles
large-count parents, with target undershoots retained. -/
theorem minOneMax_source_cappedHarmonicDrift_le {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (hlog : 0 < Real.log (n : ℝ))
    (hdelta : 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ)) < 1)
    (r : ℕ) (hr : r ≤ n - ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
      (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊) (x : BitString n) :
    let a := n - ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
      (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊
    (∑ y : BitString n, onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
      ((harmonicReal (min (oneCount x) a) - harmonicReal (min (oneCount x) r)) -
        (harmonicReal (min (oneCount y) a) - harmonicReal (min (oneCount y) r)))) ≤
    p * (1 - p) ^ (n - 1) * (1 + 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ))) := by
  classical
  let a := n - ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
    (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊
  let V := sourceCappedHarmonic a r
  let P := onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))
  let B := p * (1 - p) ^ (n - 1) * (1 + 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ)))
  have hra : r ≤ a := hr
  have hp1 : p < 1 := by linarith
  change (∑ y : BitString n, P x y * (V (oneCount x) - V (oneCount y))) ≤ B
  have hlocal (z : BitString n) (hz : oneCount z ≤ a) :
      (∑ y : BitString n, P z y * (V (oneCount z) - V (oneCount y))) ≤ B := by
    rw [minOneMax_countTest_decrement_eq_masks]
    calc
      _ ≤ ∑ M : MutationMask n, mutationMaskWeight p M *
          (harmonicReal (oneCount z) - harmonicReal (min (oneCount z) (oneCount (mutateWithMask z M)))) := by
        apply Finset.sum_le_sum
        intro M _
        exact mul_le_mul_of_nonneg_left (sourceCappedHarmonic_decrement_le hz (min_le_left _ _))
          (mutationMaskWeight_nonneg hp0.le hp1.le M)
      _ = ∑ y : BitString n, P z y * (harmonicReal (oneCount z) - harmonicReal (oneCount y)) :=
        (minOneMax_countTest_decrement_eq_masks p harmonicReal z).symm
      _ ≤ B := minOneMax_source_harmonicDrift_le hp0 hp1 hlog hdelta z hz
  by_cases hx : oneCount x ≤ a
  · exact hlocal x hx
  · have hax : a ≤ oneCount x := by omega
    have han : a ≤ n := Nat.sub_le _ _
    obtain ⟨S, _hS, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : MutationMask n)) (n := a) (by simpa using han)
    let z : BitString n := mutateWithMask (allZeros n) S
    have hz : oneCount z = a := by
      calc
        oneCount z = ∑ j : Fin n, if j ∈ S then (1 : ℕ) else 0 := by
          unfold oneCount
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ S <;> simp [z, mutateWithMask, allZeros, hj, flipBit, bitValue]
        _ = S.card := by rw [Finset.sum_ite_mem_eq]; simp
        _ = a := hScard
    have hexpect : (∑ M : MutationMask n, mutationMaskWeight p M * V (oneCount (mutateWithMask z M))) ≤
        ∑ M : MutationMask n, mutationMaskWeight p M * V (oneCount (mutateWithMask x M)) := by
      apply finiteCount_expectation_mono_of_cdf
        (mutationMaskWeight p) (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask z M))
        (fun M : MutationMask n => oneCount (mutateWithMask x M)) n
        (mutationMaskWeight_sum n p) (mutationMaskWeight_sum n p)
        (fun M => oneCount_le _) (fun M => oneCount_le _)
      · intro j
        exact independentBitMutation_oneCount_cdf_antitone hp0.le hpHalf z x (by rw [hz]; exact hax) j
      · exact sourceCappedHarmonic_mono hra
    calc
      _ = harmonicReal a - harmonicReal r - ∑ M : MutationMask n, mutationMaskWeight p M *
          V (oneCount (mutateWithMask x M)) := sourceCappedHarmonic_drift_eq_raw p hra x hax
      _ ≤ harmonicReal a - harmonicReal r - ∑ M : MutationMask n, mutationMaskWeight p M *
          V (oneCount (mutateWithMask z M)) := sub_le_sub_left hexpect _
      _ = ∑ y : BitString n, P z y * (V (oneCount z) - V (oneCount y)) :=
        (sourceCappedHarmonic_drift_eq_raw p hra z (by rw [hz])).symm
      _ ≤ B := hlocal z hz.le

end ECRuntime
