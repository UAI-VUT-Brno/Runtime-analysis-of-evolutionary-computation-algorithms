import ECRuntime.OneMaxIndependentBitIntervalDrift
import ECRuntime.OneMaxIndependentBitRareCalibration
import ECRuntime.GenericFixedTargetAdditiveDriftLower

open scoped BigOperators ENNReal
open Filter
namespace ECRuntime

private noncomputable def clippedLogValue (ell u i : ℕ) : ℝ :=
  if ell < i ∧ i ≤ u then Real.log ((i : ℝ) / (ell : ℝ)) else 0

/-- The source lower-bound potential on the original minimizing OneMax chain. -/
noncomputable def minOneMaxSourceLogPotential {n : ℕ} (p : ℝ) (x : BitString n) : ℝ :=
  clippedLogValue ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
    ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊ (oneCount x)

private theorem clippedLogValue_nonneg {ell u i : ℕ} (hell : 1 ≤ ell) :
    0 ≤ clippedLogValue ell u i := by
  have he : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  unfold clippedLogValue
  split_ifs with hi
  · apply Real.log_nonneg
    apply (le_div_iff₀ he).2
    have hh : (ell : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_lt hi.1
    simpa only [one_mul] using hh
  · exact le_rfl

private theorem clippedLogValue_ge_log {ell u j : ℕ}
    (hell : 1 ≤ ell) (hju : j ≤ u) :
    Real.log ((j : ℝ) / (ell : ℝ)) ≤ clippedLogValue ell u j := by
  have he : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  by_cases hj : ell < j
  · simp [clippedLogValue, hj, hju]
  · simp only [clippedLogValue, if_neg (show ¬ (ell < j ∧ j ≤ u) from fun h => hj h.1)]
    apply Real.log_nonpos (div_nonneg (Nat.cast_nonneg j) he.le)
    apply (div_le_iff₀ he).2
    have hh : (j : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (show j ≤ ell by omega)
    simpa only [one_mul] using hh

private theorem logRatio_drop_le {a I J c : ℝ}
    (ha : 0 < a) (hI : 0 < I) (hJ : 0 < J)
    (hc : 0 < c) (hcJ : c ≤ J) (hJI : J ≤ I) :
    Real.log (I / a) - Real.log (J / a) ≤ (I - J) / c := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hI hJ)
  rw [Real.log_div hI.ne' hJ.ne'] at hh
  rw [Real.log_div hI.ne' ha.ne', Real.log_div hJ.ne' ha.ne']
  calc
    _ = Real.log I - Real.log J := by ring
    _ ≤ I / J - 1 := hh
    _ = (I - J) / J := by field_simp [hJ.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hJI) hc hcJ

private theorem clippedLogValue_smallDrop {ell u i j : ℕ} {c : ℝ}
    (hell : 1 ≤ ell) (hi : ell < i ∧ i ≤ u) (hji : j ≤ i)
    (hj : 0 < j) (hc : 0 < c) (hcj : c ≤ (j : ℝ)) :
    clippedLogValue ell u i - clippedLogValue ell u j ≤
      ((i : ℝ) - (j : ℝ)) / c := by
  have he : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hiR : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hvi : clippedLogValue ell u i = Real.log ((i : ℝ) / (ell : ℝ)) := if_pos hi
  calc
    _ ≤ Real.log ((i : ℝ) / (ell : ℝ)) - Real.log ((j : ℝ) / (ell : ℝ)) := by
      rw [hvi]
      exact sub_le_sub_left (clippedLogValue_ge_log hell (hji.trans hi.2)) _
    _ ≤ _ := logRatio_drop_le he hiR hjR hc hcj hjiR

private theorem clippedLogValue_le_log_dimension {ell u i n : ℕ}
    (hell : 1 ≤ ell) (hin : i ≤ n) (hn : 1 ≤ n) :
    clippedLogValue ell u i ≤ Real.log (n : ℝ) := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hnR
  unfold clippedLogValue
  split_ifs with hi
  · have he : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
    have hepos : 0 < (ell : ℝ) := by linarith
    have hipos : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    apply Real.log_le_log (div_pos hipos hepos)
    apply (div_le_iff₀ hepos).2
    have hinR : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    nlinarith only [hinR, mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg n)]
  · exact hlog

private theorem clippedLogValue_splitDrop {ell u i j n : ℕ}
    (hell : 1 ≤ ell) (hi : ell < i ∧ i ≤ u) (hji : j ≤ i)
    (hin : i ≤ n) (hn : 1 ≤ n) (hlog : 1 < Real.log (n : ℝ)) :
    clippedLogValue ell u i - clippedLogValue ell u j ≤
      ((i : ℝ) - (j : ℝ)) / ((i : ℝ) - (i : ℝ) / Real.log (n : ℝ)) +
        Real.log (n : ℝ) *
          (if ⌊(i : ℝ) / Real.log (n : ℝ)⌋₊ + 1 ≤ i - j then 1 else 0) := by
  let I : ℝ := i
  let L : ℝ := Real.log (n : ℝ)
  have hI : 0 < I := by dsimp [I]; exact_mod_cast (show 0 < i by omega)
  have hL : 0 < L := lt_trans (by norm_num) hlog
  have hc : 0 < I - I / L := by
    have hh := mul_pos hI (sub_pos.mpr hlog)
    have hlt : I / L < I := (div_lt_iff₀ hL).2 (by nlinarith only [hh])
    exact sub_pos.mpr hlt
  by_cases hrare : ⌊(i : ℝ) / Real.log (n : ℝ)⌋₊ + 1 ≤ i - j
  · rw [if_pos hrare, mul_one]
    have hu := clippedLogValue_le_log_dimension (u := u) hell hin hn
    have hv := clippedLogValue_nonneg (u := u) (i := j) hell
    have hdrop : 0 ≤ ((i : ℝ) - (j : ℝ)) / (I - I / L) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)) hc.le
    linarith
  · rw [if_neg hrare, mul_zero, add_zero]
    have hsmall : i - j ≤ ⌊(i : ℝ) / Real.log (n : ℝ)⌋₊ := by omega
    have hfloor : (⌊I / L⌋₊ : ℝ) ≤ I / L := Nat.floor_le (div_nonneg hI.le hL.le)
    have hdrop : I - (j : ℝ) ≤ I / L := by
      change (i : ℝ) - (j : ℝ) ≤ _
      rw [← Nat.cast_sub hji]
      have hh : ((i - j : ℕ) : ℝ) ≤ (⌊I / L⌋₊ : ℝ) := by exact_mod_cast hsmall
      exact hh.trans hfloor
    have hcj : I - I / L ≤ (j : ℝ) := by linarith only [hdrop]
    have hj : 0 < j := by exact_mod_cast (lt_of_lt_of_le hc hcj)
    exact clippedLogValue_smallDrop hell hi hji hj hc hcj

/-- Actual global logarithmic-potential drift, uniformly in the mutation rate.
The original transition is used, including every state outside the interval. -/
theorem minOneMaxSourceLogPotential_eventual_drift_cap :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → ∀ x : BitString n,
      (∑ y : BitString n,
        onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
          (minOneMaxSourceLogPotential p x - minOneMaxSourceLogPotential p y)) ≤
        p * (1 - p) ^ n *
          (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
            Real.log (n : ℝ) / (n : ℝ) ^ 3) := by
  classical
  have hlogevent : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (1 : ℝ))
  filter_upwards [minOneMax_largeDecrease_eventually_le_rateFailurePower,
    hlogevent, eventually_ge_atTop (1 : ℕ)] with n htail hlog hn
  intro p hp0 hpHalf x
  let L : ℝ := Real.log (n : ℝ)
  let ell : ℕ := ⌈max ((n : ℝ) * p) 1 * L ^ 2⌉₊
  let u : ℕ := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * L)⌋₊
  let V : BitString n → ℝ := minOneMaxSourceLogPotential p
  let P := onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))
  let d : ℝ := p * (1 - p) ^ n
  have hL : 0 < L := lt_trans (by norm_num) hlog
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < 1 - 1 / L := by
    have hh : 1 / L < 1 := (div_lt_iff₀ hL).2 (by linarith)
    linarith
  have hell : 1 ≤ ell := by
    apply Nat.one_le_ceil_iff.mpr
    have hA : 0 < max ((n : ℝ) * p) 1 :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact mul_pos hA (pow_pos hL 2)
  have hV : ∀ y : BitString n, 0 ≤ V y := by
    intro y
    exact clippedLogValue_nonneg hell
  have hcap0 : 0 ≤ d * (Real.exp (3 / L) / (1 - 1 / L) + L / (n : ℝ) ^ 3) := by
    dsimp only [d]
    positivity
  change (∑ y : BitString n, P x y * (V x - V y)) ≤
    d * (Real.exp (3 / L) / (1 - 1 / L) + L / (n : ℝ) ^ 3)
  by_cases hx : ell < oneCount x ∧ oneCount x ≤ u
  · let I : ℝ := oneCount x
    let c : ℝ := I - I / L
    let S : MutationMask n → BitString n :=
      selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x
    let w : MutationMask n → ℝ := mutationMaskWeight p
    have hi0 : 0 < oneCount x := by omega
    have hI : 0 < I := by dsimp only [I]; exact_mod_cast hi0
    have hc : 0 < c := by
      have hh := mul_pos hI (sub_pos.mpr hlog)
      have hlt : I / L < I := (div_lt_iff₀ hL).2 (by nlinarith only [hh])
      exact sub_pos.mpr hlt
    have hsource := minOneMax_expectedProgress_le_uniformRelative
      (by omega) hp0 hpHalf hL x hi0 hx.2
    have helow : max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2 ≤ (oneCount x : ℝ) := by
      have hh : max ((n : ℝ) * p) 1 * L ^ 2 ≤ (ell : ℝ) := Nat.le_ceil _
      have hi : (ell : ℝ) ≤ (oneCount x : ℝ) := by exact_mod_cast Nat.le_of_lt hx.1
      exact hh.trans hi
    have hrare := htail p hp0 hpHalf x helow
    have hpushV : (∑ y : BitString n, P x y * (V x - V y)) =
        ∑ M : MutationMask n, w M * (V x - V (S M)) :=
      pushforwardWeight_expectation w S (fun y => V x - V y)
    have hpushD : (∑ M : MutationMask n, w M * (I - (oneCount (S M) : ℝ))) =
        ∑ y : BitString n, P x y * (I - (oneCount y : ℝ)) :=
      (pushforwardWeight_expectation w S (fun y => I - (oneCount y : ℝ))).symm
    have hD : (∑ M : MutationMask n, w M * (I - (oneCount (S M) : ℝ))) ≤
        I * d * Real.exp (3 / L) := by
      rw [hpushD]
      calc
        _ ≤ I * p * (1 - p) ^ n * Real.exp (3 / L) := hsource
        _ = _ := by dsimp only [d]; ring
    have hpushE : (∑ M : MutationMask n, w M *
        (if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount (S M) then (1 : ℝ) else 0)) =
        finiteEventMass (P x) (fun y => ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount y) := by
      change _ = finiteEventMass (pushforwardWeight w S)
        (fun y => ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount y)
      simpa only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq,
        mul_ite, mul_one, mul_zero] using
        (pushforwardWeight_expectation w S
          (fun y => if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount y then (1 : ℝ) else 0)).symm
    have hE : (∑ M : MutationMask n, w M *
        (if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount (S M) then (1 : ℝ) else 0)) ≤
        d / (n : ℝ) ^ 3 := by
      rw [hpushE]
      exact hrare
    have hpoint (M : MutationMask n) :
        V x - V (S M) ≤ (I - (oneCount (S M) : ℝ)) / c + L *
          (if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount (S M) then (1 : ℝ) else 0) := by
      have hji : oneCount (S M) ≤ oneCount x := by
        dsimp only [S]
        rw [minOneMax_selected_count]
        exact min_le_left _ _
      exact clippedLogValue_splitDrop hell hx hji (oneCount_le x) hn hlog
    calc
      (∑ y : BitString n, P x y * (V x - V y)) =
          ∑ M : MutationMask n, w M * (V x - V (S M)) := hpushV
      _ ≤ ∑ M : MutationMask n, w M *
          ((I - (oneCount (S M) : ℝ)) / c + L *
            (if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount (S M) then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro M _
        exact mul_le_mul_of_nonneg_left (hpoint M) (mutationMaskWeight_nonneg hp0.le hp1.le M)
      _ = (∑ M : MutationMask n, w M * (I - (oneCount (S M) : ℝ))) / c +
          L * (∑ M : MutationMask n, w M *
            (if ⌊I / L⌋₊ + 1 ≤ oneCount x - oneCount (S M) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro M _
        ring
      _ ≤ (I * d * Real.exp (3 / L)) / c + L * (d / (n : ℝ) ^ 3) :=
        add_le_add (div_le_div_of_nonneg_right hD hc.le) (mul_le_mul_of_nonneg_left hE hL.le)
      _ = d * (Real.exp (3 / L) / (1 - 1 / L) + L / (n : ℝ) ^ 3) := by
        have hcEq : c = I * (1 - 1 / L) := by dsimp only [c]; ring
        rw [hcEq]
        field_simp [hI.ne', hden.ne', hN.ne']
  · have hVx : V x = 0 := if_neg hx
    calc
      (∑ y : BitString n, P x y * (V x - V y)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro y _
        have hPxy : 0 ≤ P x y := (onePlusOneTransition_stochastic hp0.le hp1.le _).1 x y
        have hdrop : V x - V y ≤ 0 := by rw [hVx]; linarith [hV y]
        exact mul_nonpos_of_nonneg_of_nonpos hPxy hdrop
      _ ≤ _ := hcap0

/-- The clipped source potential gives an actual optimum-hitting-time lower
bound; infinity is retained and no finiteness assumption is imposed. -/
theorem minOneMaxSourceLogPotential_eventual_runtimeLower :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → ∀ x : BitString n,
      ENNReal.ofReal (minOneMaxSourceLogPotential p x /
        (p * (1 - p) ^ n *
          (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
            Real.log (n : ℝ) / (n : ℝ) ^ 3))) ≤
        runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
          {allZeros n} x := by
  have hlogevent : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (1 : ℝ))
  filter_upwards [minOneMaxSourceLogPotential_eventual_drift_cap, hlogevent,
    eventually_ge_atTop (1 : ℕ)] with n hcap hlog hn
  intro p hp0 hpHalf x
  have hL : 0 < Real.log (n : ℝ) := by linarith
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : p < 1 := by linarith
  have hden : 0 < 1 - 1 / Real.log (n : ℝ) := by
    have hh : 1 / Real.log (n : ℝ) < 1 := (div_lt_iff₀ hL).2 (by linarith)
    linarith
  have hell : 1 ≤ ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊ := by
    apply Nat.one_le_ceil_iff.mpr
    have hA : 0 < max ((n : ℝ) * p) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  have hV : ∀ y : BitString n, 0 ≤ minOneMaxSourceLogPotential p y :=
    fun _ => clippedLogValue_nonneg hell
  have hzero : ∀ y ∈ ({allZeros n} : Set (BitString n)), minOneMaxSourceLogPotential p y = 0 := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp [minOneMaxSourceLogPotential, clippedLogValue]
  have hdelta : 0 < p * (1 - p) ^ n *
      (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
        Real.log (n : ℝ) / (n : ℝ) ^ 3) := by
    have hq : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  by_cases hx : x ∈ ({allZeros n} : Set (BitString n))
  · rw [hzero x hx, zero_div, ENNReal.ofReal_zero]
    exact zero_le
  · convert (proposed_genericFixedTarget_additiveDrift_runtimeLower _
      (onePlusOneTransition_stochastic hp0.le hp1.le _) {allZeros n}
      (minOneMaxSourceLogPotential p) hV hzero _ hdelta
      (fun y _ => hcap p hp0 hpHalf y) x hx) using 1
    exact @runtimeSup_congr_target (BitString n) inferInstance
      (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
      ({allZeros n} : Set (BitString n)) ({allZeros n} : Set (BitString n))
      (fun a => Set.decidableSingleton a (allZeros n))
      (fun a => Classical.propDecidable (a ∈ ({allZeros n} : Set (BitString n)))) rfl x

end ECRuntime
