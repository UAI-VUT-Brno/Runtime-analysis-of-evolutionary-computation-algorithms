import ECRuntime.OneMaxSourceInterval
import ECRuntime.ConstantExitRuntime
import ECRuntime.HistoryMutationOptimumTransport

open scoped BigOperators ENNReal
open Filter
namespace ECRuntime

/-- Survival at equal levels is independent of the chosen decidability instances. -/
theorem finiteLevelSurvival_level_congr {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (A B : Set α)
    [dA : DecidablePred (fun x => x ∈ A)] [dB : DecidablePred (fun x => x ∈ B)]
    (hAB : A = B) (t : ℕ) (x : α) :
    finiteLevelSurvival P A t x = finiteLevelSurvival P B t x := by
  subst B
  have hinst : dA = dB := Subsingleton.elim _ _
  cases hinst
  rfl

private theorem minOneMax_runtime_count_mono {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (a b : BitString n) (hab : oneCount a ≤ oneCount b) :
    runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} a ≤
      runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} b := by
  have hp1 : p ≤ 1 := by linarith
  let P := onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))
  have hP := onePlusOneTransition_stochastic hp0 hp1 (fun z : BitString n => -(oneCount z : ℝ))
  have hlevel : ({allZeros n} : Set (BitString n))ᶜ = {z | 0 < oneCount z} := by
    ext z
    change z ≠ allZeros n ↔ 0 < oneCount z
    exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point z))).symm
  have hsurv (t : ℕ) (z : BitString n) :
      finiteLevelSurvival P ({allZeros n} : Set (BitString n))ᶜ t z = minOneMaxSurvival p t z :=
    finiteLevelSurvival_level_congr P _ _ hlevel t z
  rw [candidate_runtimeSup_eq_survival_tsum P {allZeros n} hP a,
    candidate_runtimeSup_eq_survival_tsum P {allZeros n} hP b]
  apply ENNReal.tsum_le_tsum
  intro t
  rw [hsurv t a, hsurv t b]
  exact ENNReal.ofReal_le_ofReal (minOneMaxSurvival_count_mono hp0 hpHalf t a b hab)

/-- Uniform source-envelope lower bound for every actual high-count start.
Rate admissibility and interval geometry are derived from the source envelope. -/
theorem minOneMaxSource_highStart_eventual_runtimeLower
    (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p →
      p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) →
      let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
      let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8
      let delta := p * (1 - p) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
      ∀ x : BitString n, U ≤ oneCount x →
        ENNReal.ofReal (M / delta) ≤
          runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} x := by
  have hEnvelope : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps)) atTop (nhds (0 : ℝ)) := by
    have heq : (-(2 / 3 : ℝ) - eps) = -((2 / 3 : ℝ) + eps) := by ring
    rw [heq]
    have hpos : 0 < (2 / 3 : ℝ) + eps := by linarith
    have hpow := (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, mul_zero] using hpow.const_mul C
  have hRate : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) < (1 / 2 : ℝ) :=
    hEnvelope.eventually (Iio_mem_nhds (by norm_num))
  have hlogevent : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (1 : ℝ))
  filter_upwards [minOneMaxSourceInterval_eventual C eps hC heps,
    minOneMaxSourceLogPotential_eventual_runtimeLower, hlogevent,
    eventually_ge_atTop (1 : ℕ), hRate] with n hinterval hruntime hlog hn hRateN
  intro p hp0 hsrc
  have hpHalf : p ≤ 1 / 2 := hsrc.trans hRateN.le
  let ell : ℕ := ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
  let U : ℕ := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
  let M : ℝ := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
    3 * Real.log (Real.log (n : ℝ)) - Real.log 8
  let delta : ℝ := p * (1 - p) ^ n *
    (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
  change ∀ x : BitString n, U ≤ oneCount x → ENNReal.ofReal (M / delta) ≤
    runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} x
  intro x hx
  have hgeometry := hinterval p hp0 hsrc
  change 1 ≤ ell ∧ ell < U ∧ U ≤ n ∧ M ≤ Real.log ((U : ℝ) / (ell : ℝ)) at hgeometry
  obtain ⟨hell, hsep, hUn, hM⟩ := hgeometry
  have hL : 0 < Real.log (n : ℝ) := by linarith
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < 1 - 1 / Real.log (n : ℝ) := by
    have hh : 1 / Real.log (n : ℝ) < 1 := (div_lt_iff₀ hL).2 (by linarith)
    linarith
  have hd : 0 < delta := by dsimp only [delta]; positivity
  obtain ⟨B, _hB, hBU⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : MutationMask n)) (n := U) (by simpa using hUn)
  let y : BitString n := mutateWithMask (allZeros n) B
  have hy : oneCount y = U := by
    calc
      oneCount y = ∑ j : Fin n, if j ∈ B then (1 : ℕ) else 0 := by
        unfold oneCount
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ B <;> simp [y, mutateWithMask, allZeros, hj, flipBit, bitValue]
      _ = B.card := by rw [Finset.sum_ite_mem_eq]; simp
      _ = U := hBU
  have hVy : minOneMaxSourceLogPotential p y = Real.log ((U : ℝ) / (ell : ℝ)) := by
    change (if ell < oneCount y ∧ oneCount y ≤ U then
      Real.log ((oneCount y : ℝ) / (ell : ℝ)) else 0) = _
    rw [hy, if_pos ⟨hsep, le_rfl⟩]
  have hstart : ENNReal.ofReal (Real.log ((U : ℝ) / (ell : ℝ)) / delta) ≤
      runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} y := by
    have hh := hruntime p hp0 hpHalf y
    rw [hVy] at hh
    exact hh
  calc
    ENNReal.ofReal (M / delta) ≤ ENNReal.ofReal (Real.log ((U : ℝ) / (ell : ℝ)) / delta) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hM hd.le)
    _ ≤ runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} y := hstart
    _ ≤ runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} x :=
      minOneMax_runtime_count_mono hp0.le hpHalf y x (by rw [hy]; exact hx)

end ECRuntime
