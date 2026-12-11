import ECRuntime.OneMaxIndependentBitLogDrift

open scoped BigOperators
open Filter
namespace ECRuntime

private theorem sourceLogMaximum_identity {N p : ℝ} (hN : 0 < N) (hp : 0 < p) :
    Real.log N - 3 * Real.log (max (N * p) 1) =
      min (Real.log N) (Real.log (1 / (p ^ 3 * N ^ 2))) := by
  have hQ : Real.log (1 / (p ^ 3 * N ^ 2)) = Real.log N - 3 * Real.log (N * p) := by
    rw [one_div, Real.log_inv,
      Real.log_mul (pow_ne_zero 3 hp.ne') (pow_ne_zero 2 hN.ne'),
      Real.log_pow, Real.log_pow, Real.log_mul hN.ne' hp.ne']
    ring
  by_cases ha : N * p ≤ 1
  · have hla : Real.log (N * p) ≤ 0 := Real.log_nonpos (mul_pos hN hp).le ha
    have horder : Real.log N ≤ Real.log (1 / (p ^ 3 * N ^ 2)) := by rw [hQ]; linarith only [hla]
    rw [max_eq_right ha, Real.log_one, mul_zero, sub_zero, min_eq_left horder]
  · have ha' : 1 ≤ N * p := le_of_lt (lt_of_not_ge ha)
    have hla : 0 ≤ Real.log (N * p) := Real.log_nonneg ha'
    have horder : Real.log (1 / (p ^ 3 * N ^ 2)) ≤ Real.log N := by rw [hQ]; linarith only [hla]
    rw [max_eq_left ha', min_eq_right horder, hQ]

private theorem sourceInterval_rounding {n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hL1 : 1 ≤ Real.log (n : ℝ))
    (hsmall : 8 * (max ((n : ℝ) * p) 1) ^ 3 * Real.log (n : ℝ) ^ 3 < (n : ℝ)) :
    let ell := ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
    let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
    1 ≤ ell ∧ ell < U ∧ U ≤ n ∧
      min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8 ≤ Real.log ((U : ℝ) / (ell : ℝ)) := by
  let N : ℝ := n
  let L : ℝ := Real.log N
  let A : ℝ := max (N * p) 1
  let ell : ℕ := ⌈A * L ^ 2⌉₊
  let U : ℕ := ⌊N / (2 * A ^ 2 * L)⌋₊
  let y : ℝ := N / (2 * A ^ 2 * L)
  change 1 ≤ ell ∧ ell < U ∧ U ≤ n ∧ _ ≤ Real.log ((U : ℝ) / (ell : ℝ))
  change 1 ≤ L at hL1
  change 8 * A ^ 3 * L ^ 3 < N at hsmall
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hL1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA1
  have hD : 0 < 8 * A ^ 3 * L ^ 3 := by positivity
  have hT : 0 < 2 * A ^ 2 * L := by positivity
  have hLsq : 1 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  have hAL : 1 ≤ A * L ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hA1) (sq_nonneg L)
    nlinarith only [hh, hLsq]
  have hell : 1 ≤ ell := Nat.one_le_ceil_iff.mpr (mul_pos hA (pow_pos hL 2))
  have hepos : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have helim : (ell : ℝ) ≤ 2 * A * L ^ 2 := by
    have hh : (ell : ℝ) < A * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh, hAL]
  have hybig : 4 * A * L ^ 2 < y := by
    apply (lt_div_iff₀ hT).2
    nlinarith only [hsmall]
  have hy4 : 4 < y := by nlinarith only [hybig, hAL]
  have hfloor : y < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  have hUlow : N / (4 * A ^ 2 * L) ≤ (U : ℝ) := by
    have hh : N / (4 * A ^ 2 * L) = y / 2 := by dsimp only [y]; field_simp [hA.ne', hL.ne']; ring
    rw [hh]
    linarith only [hfloor, hy4]
  have hratio : N / (8 * A ^ 3 * L ^ 3) ≤ (U : ℝ) / (ell : ℝ) := by
    calc
      _ = (N / (4 * A ^ 2 * L)) / (2 * A * L ^ 2) := by field_simp [hA.ne', hL.ne']; ring
      _ ≤ (U : ℝ) / (2 * A * L ^ 2) := div_le_div_of_nonneg_right hUlow (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg U) hepos helim
  have hsep : ell < U := by
    have hh : 1 < N / (8 * A ^ 3 * L ^ 3) :=
      (lt_div_iff₀ hD).2 (by simpa only [one_mul] using hsmall)
    have hh' : (ell : ℝ) < (U : ℝ) := by
      have hr : 1 < (U : ℝ) / (ell : ℝ) := lt_of_lt_of_le hh hratio
      simpa only [one_mul] using (lt_div_iff₀ hepos).1 hr
    exact_mod_cast hh'
  have hAsq : 1 ≤ A ^ 2 := by nlinarith [sq_nonneg (A - 1)]
  have hTs : 1 ≤ 2 * A ^ 2 * L := by
    have hh := mul_nonneg (sub_nonneg.mpr hAsq) hL.le
    nlinarith only [hh, hL1]
  have hUn : U ≤ n := by
    have hf : (U : ℝ) ≤ y := Nat.floor_le (div_nonneg hN.le hT.le)
    have hyN : y ≤ N := by
      apply (div_le_iff₀ hT).2
      have hh := mul_nonneg hN.le (sub_nonneg.mpr hTs)
      nlinarith only [hh]
    have hh : (U : ℝ) ≤ (n : ℝ) := hf.trans hyN
    exact_mod_cast hh
  have hlogD : Real.log (8 * A ^ 3 * L ^ 3) = Real.log 8 + 3 * Real.log A + 3 * Real.log L := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA.ne')) (pow_ne_zero 3 hL.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 3 hA.ne'), Real.log_pow, Real.log_pow]
    norm_num
  have hlogratio := Real.log_le_log (div_pos hN hD) hratio
  rw [Real.log_div hN.ne' hD.ne', hlogD] at hlogratio
  have hmin : Real.log N - 3 * Real.log A =
      min (Real.log N) (Real.log (1 / (p ^ 3 * N ^ 2))) := sourceLogMaximum_identity hN hp
  refine ⟨hell, hsep, hUn, ?_⟩
  rw [← hmin]
  change Real.log N - 3 * Real.log A - 3 * Real.log L - Real.log 8 ≤ _
  linarith only [hlogratio]

private theorem sourceEnvelope_small_eventually (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ Real.log (n : ℝ) ∧
      ∀ p : ℝ, 0 < p → p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) →
        8 * (max ((n : ℝ) * p) 1) ^ 3 * Real.log (n : ℝ) ^ 3 < (n : ℝ) := by
  let K : ℝ := Real.log 8 + 3 * |Real.log C|
  let gamma : ℝ := min 1 (3 * eps)
  have hgamma : 0 < gamma := lt_min (by norm_num) (by linarith)
  have hgamma1 : gamma ≤ 1 := min_le_left _ _
  have hgammae : gamma ≤ 3 * eps := min_le_right _ _
  have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds (0 : ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hT
  have hInv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hT
  have hKR : Tendsto (fun n : ℕ => K / Real.log (n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul K
  have hSum : Tendsto (fun n : ℕ => K / Real.log (n : ℝ) +
      3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero, zero_add] using hKR.add (hLL.const_mul 3)
  have hRatio : Tendsto (fun n : ℕ => (K + 3 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      atTop (nhds (0 : ℝ)) := by
    apply hSum.congr
    intro n
    ring
  have hBudget : ∀ᶠ n : ℕ in atTop,
      (K + 3 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) < gamma :=
    hRatio.eventually (Iio_mem_nhds hgamma)
  filter_upwards [hBudget, hT.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hb hL1 hn
  refine ⟨by omega, hL1, ?_⟩
  intro p hp hsrc
  let N : ℝ := n
  let L : ℝ := Real.log N
  let A : ℝ := max (N * p) 1
  change p ≤ C * N ^ (-(2 / 3 : ℝ) - eps) at hsrc
  change 1 ≤ L at hL1
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hL1
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hbudget : K + 3 * Real.log L < gamma * L := (div_lt_iff₀ hL).1 hb
  have hbudget1 : K + 3 * Real.log L < L := by
    have hh := mul_le_mul_of_nonneg_right hgamma1 hL.le
    linarith only [hbudget, hh]
  have hbudgete : K + 3 * Real.log L < 3 * eps * L := by
    have hh := mul_le_mul_of_nonneg_right hgammae hL.le
    nlinarith only [hbudget, hh]
  have hpow : 0 < N ^ (-(2 / 3 : ℝ) - eps) := Real.rpow_pos_of_pos hN _
  have hpLog : Real.log p ≤ Real.log C + (-(2 / 3 : ℝ) - eps) * L := by
    have hh := Real.log_le_log hp hsrc
    rw [Real.log_mul hC.ne' hpow.ne', Real.log_rpow hN] at hh
    exact hh
  have hprodLog : Real.log (8 * A ^ 3 * L ^ 3) = Real.log 8 + 3 * Real.log A + 3 * Real.log L := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA.ne')) (pow_ne_zero 3 hL.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 3 hA.ne'), Real.log_pow, Real.log_pow]
    norm_num
  have hlogsmall : Real.log (8 * A ^ 3 * L ^ 3) < Real.log N := by
    rw [hprodLog]
    change Real.log 8 + 3 * Real.log A + 3 * Real.log L < L
    by_cases ha : N * p ≤ 1
    · have hAe : A = 1 := max_eq_right ha
      rw [hAe, Real.log_one, mul_zero, add_zero]
      dsimp only [K] at hbudget1
      linarith only [hbudget1, abs_nonneg (Real.log C)]
    · have ha' : 1 ≤ N * p := le_of_lt (lt_of_not_ge ha)
      have hlogA : Real.log A ≤ Real.log C + (1 / 3 - eps) * L := by
        rw [show A = N * p from max_eq_left ha', Real.log_mul hN.ne' hp.ne']
        change L + Real.log p ≤ Real.log C + (1 / 3 - eps) * L
        nlinarith only [hpLog]
      dsimp only [K] at hbudgete
      have hcabs := le_abs_self (Real.log C)
      nlinarith only [hlogA, hbudgete, hcabs]
  exact (Real.log_lt_log_iff (by positivity : 0 < 8 * A ^ 3 * L ^ 3) hN).1 hlogsmall

/-- The actual source cuts separate uniformly over the published small-rate
envelope, with an explicit rounded logarithmic interval width. -/
theorem minOneMaxSourceInterval_eventual (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p →
      p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) →
      let ell := ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
      let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
      1 ≤ ell ∧ ell < U ∧ U ≤ n ∧
        min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
          3 * Real.log (Real.log (n : ℝ)) - Real.log 8 ≤ Real.log ((U : ℝ) / (ell : ℝ)) := by
  filter_upwards [sourceEnvelope_small_eventually C eps hC heps] with n hgood
  intro p hp hsrc
  exact sourceInterval_rounding hgood.1 hp hgood.2.1 (hgood.2.2 p hp hsrc)

end ECRuntime
