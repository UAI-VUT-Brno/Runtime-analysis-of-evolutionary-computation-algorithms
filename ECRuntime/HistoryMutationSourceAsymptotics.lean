import ECRuntime.HistoryMutationQueryMeanLower

open scoped BigOperators
open Filter MeasureTheory
namespace ECRuntime

private theorem sourcePrincipalLog_lower {N p C eps gamma : ℝ}
    (hN : 1 < N) (hp : 0 < p) (hC : 0 < C)
    (hsrc : p ≤ C * N ^ (-(2 / 3 : ℝ) - eps))
    (hg1 : 2 * gamma ≤ 1) (hge : 2 * gamma ≤ 3 * eps)
    (habs : 3 * |Real.log C| ≤ gamma * Real.log N) :
    gamma * Real.log N ≤ min (Real.log N) (Real.log (1 / (p ^ 3 * N ^ 2))) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlogp := Real.log_le_log hp hsrc
  rw [Real.log_mul hC.ne' (ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < N) _)),
    Real.log_rpow (by linarith : 0 < N)] at hlogp
  have hQ : Real.log (1 / (p ^ 3 * N ^ 2)) = -3 * Real.log p - 2 * Real.log N := by
    rw [one_div, Real.log_inv, Real.log_mul (pow_ne_zero 3 hp.ne')
      (pow_ne_zero 2 (ne_of_gt (by linarith : 0 < N))), Real.log_pow, Real.log_pow]
    ring
  apply le_min
  · nlinarith
  · rw [hQ]
    have he := mul_le_mul_of_nonneg_right hge hL.le
    have hc := le_abs_self (Real.log C)
    nlinarith

/-- Source Theorem6.5's leading-order lower bound for the genuine initialized
Algorithm2 query index, uniform over rates, history policies, targets and a
fixed polynomial initialization budget. -/
theorem minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    (C eps B theta : ℝ) (k : ℕ) (hC : 0 < C) (heps : 0 < eps)
    (hB : 0 < B) (htheta : 0 < theta) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, ∀ hp0 : 0 < p,
      p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) → ∀ hp1 : p ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
      ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
      ENNReal.ofReal ((1 - theta) *
        min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) /
          (p * (1 - p) ^ n)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0.le hp1 m := by
  let gamma : ℝ := min 1 (3 * eps) / 2
  let a : ℝ := min theta 1 / 8
  have hg : 0 < gamma := div_pos (lt_min (by norm_num) (by linarith)) (by norm_num)
  have ha : 0 < a := div_pos (lt_min htheta (by norm_num)) (by norm_num)
  have ha8 : a ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hat : 8 * a ≤ theta := by dsimp only [a]; linarith [min_le_left theta 1]
  have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hT
  have hLL := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hT
  have hR : Tendsto (fun n : ℕ =>
      (3 * Real.log (Real.log (n : ℝ)) + Real.log 8) / (gamma * Real.log (n : ℝ)))
      atTop (nhds (0 : ℝ)) := by
    have hh := ((hLL.const_mul 3).add (hInv.const_mul (Real.log 8))).div_const gamma
    convert hh using 1
    · ext n; dsimp only [Function.comp_def, id_eq]; ring
    · simp
  have hLogCube : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_ofNat] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hKappa : Tendsto (fun n : ℕ =>
      Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
        Real.log (n : ℝ) / (n : ℝ) ^ 3) atTop (nhds (1 : ℝ)) := by
    have hthree : Tendsto (fun n : ℕ => 3 / Real.log (n : ℝ)) atTop (nhds (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul 3
    have hone : Tendsto (fun n : ℕ => 1 - 1 / Real.log (n : ℝ)) atTop (nhds (1 : ℝ)) := by
      simpa only [one_div, sub_zero] using tendsto_const_nhds.sub hInv
    simpa only [Function.comp_def, Pi.div_apply, Real.exp_zero, div_one, add_zero] using
      ((Real.continuous_exp.tendsto 0 |>.comp hthree).div hone (by norm_num : (1 : ℝ) ≠ 0)).add hLogCube
  have hError : Tendsto (fun n : ℕ => B * (n : ℝ) ^ k * Real.exp (-(n : ℝ) / 8))
      atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
      (1 / 8) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have heq (n : ℕ) : -(1 / 8 : ℝ) * (n : ℝ) = -(n : ℝ) / 8 := by ring
    simpa only [Function.comp_def, Real.rpow_natCast, heq, mul_zero, mul_assoc] using hh.const_mul B
  have hAbs : ∀ᶠ n : ℕ in atTop, 3 * |Real.log C| ≤ gamma * Real.log (n : ℝ) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (3 * |Real.log C| / gamma))] with n hn
    simpa only [mul_comm] using (div_le_iff₀ hg).1 hn
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_meanLower C eps hC heps,
    hR.eventually (Iio_mem_nhds ha), hKappa.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + a)),
    hError.eventually (Iio_mem_nhds ha), hT.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℕ), hAbs] with n hmean hRn hKn hEn hLn hn hAn
  intro p hp0 hsrc hp1 π z m hm
  let L : ℝ := Real.log (n : ℝ)
  let S : ℝ := min L (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2)))
  let R : ℝ := 3 * Real.log L + Real.log 8
  let K : ℝ := Real.exp (3 / L) / (1 - 1 / L) + L / (n : ℝ) ^ 3
  let d : ℝ := p * (1 - p) ^ n
  let u : ℝ := ((m + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8)
  have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 1 < L := hLn
  have hS : gamma * L ≤ S := sourcePrincipalLog_lower hN hp0 hC hsrc
    (by dsimp only [gamma]; linarith [min_le_left (1 : ℝ) (3 * eps)])
    (by dsimp only [gamma]; linarith [min_le_right (1 : ℝ) (3 * eps)]) hAn
  have hSpos : 0 < S := lt_of_lt_of_le (mul_pos hg (by linarith)) hS
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL.le))
      (Real.log_nonneg (by norm_num))
  have hRsmall : R ≤ a * S := by
    have hh : R < a * (gamma * L) := (div_lt_iff₀ (mul_pos hg (by linarith))).1 hRn
    exact hh.le.trans (mul_le_mul_of_nonneg_left hS ha.le)
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu : u ≤ a := (mul_le_mul hm (le_refl (Real.exp (-(n : ℝ) / 8)))
    (Real.exp_pos _).le (mul_nonneg hB.le (pow_nonneg (Nat.cast_nonneg n) k))).trans hEn.le
  have hden : 0 < 1 - 1 / L := by
    have hh := (div_lt_one (show 0 < L by linarith)).mpr hL
    linarith
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (div_pos (Real.exp_pos _) hden) (div_nonneg (by linarith) (by positivity))
  have hKupper : K ≤ 1 + a := hKn.le
  have hnonneg : 0 ≤ 1 - u := by linarith
  have hM : 0 ≤ S - R := by nlinarith [mul_pos ha hSpos]
  have hOne : 0 < 1 - a := by linarith
  have hScalar : (1 - theta) * S * K ≤ (1 - u) * (S - R) := by
    have hprod : (1 - a) ^ 2 * S ≤ (1 - u) * (S - R) := by
      have hh := mul_le_mul (show 1 - a ≤ 1 - u by linarith)
        (show (1 - a) * S ≤ S - R by nlinarith) (mul_nonneg hOne.le hSpos.le) hnonneg
      nlinarith only [hh]
    by_cases ht : theta ≤ 1
    · have hh := mul_le_mul_of_nonneg_left hKupper (mul_nonneg (by linarith : 0 ≤ 1 - theta) hSpos.le)
      have halg : (1 - theta) * (1 + a) ≤ (1 - a) ^ 2 := by nlinarith
      have hh' := mul_le_mul_of_nonneg_right halg hSpos.le
      nlinarith only [hh, hh', hprod]
    · have hh : (1 - theta) * S * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hSpos.le) hK.le
      exact hh.trans (mul_nonneg hnonneg hM)
  by_cases hpone : p = 1
  · have hn0 : n ≠ 0 := by omega
    simp only [hpone, sub_self, zero_pow hn0, mul_zero, div_zero, ENNReal.ofReal_zero, zero_le]
  have hd : 0 < d := mul_pos hp0 (pow_pos (sub_pos.mpr (lt_of_le_of_ne hp1 hpone)) n)
  have hreal : (1 - theta) * S / d ≤ (1 - u) * ((S - R) / (d * K)) := by
    apply (div_le_iff₀ hd).2
    have heq : (1 - u) * ((S - R) / (d * K)) * d = (1 - u) * (S - R) / K := by
      field_simp [hd.ne', hK.ne']
    rw [heq]
    exact (le_div_iff₀ hK).2 hScalar
  have hbound := hmean p hp0 hsrc hp1 π z m
  have hnum : S - 3 * Real.log L - Real.log 8 = S - R := by dsimp only [R]; ring
  change ENNReal.ofReal (1 - u) *
    ENNReal.ofReal ((S - 3 * Real.log L - Real.log 8) / (d * K)) ≤ _ at hbound
  rw [hnum] at hbound
  exact (ENNReal.ofReal_le_ofReal hreal).trans
    ((ENNReal.ofReal_mul hnonneg).le.trans hbound)

private theorem substandard_principalLog_eq {N p : ℝ}
    (hN : 0 < N) (hp : 0 < p) (hnp : N * p ≤ 1) :
    min (Real.log N) (Real.log (1 / (p ^ 3 * N ^ 2))) = Real.log N := by
  have hnpLog := Real.log_nonpos (mul_pos hN hp).le hnp
  rw [Real.log_mul hN.ne' hp.ne'] at hnpLog
  have hQ : Real.log (1 / (p ^ 3 * N ^ 2)) = -3 * Real.log p - 2 * Real.log N := by
    rw [one_div, Real.log_inv, Real.log_mul (pow_ne_zero 3 hp.ne') (pow_ne_zero 2 hN.ne'),
      Real.log_pow, Real.log_pow]
    ring
  apply min_eq_left
  rw [hQ]
  nlinarith only [hnpLog]

/-- Substandard rates p=o(1/n) exceed every fixed n logn multiple for the
actual initialized Algorithm2 query-index mean, uniformly over policies,
targets and a polynomial initialization budget. -/
theorem mutationBased_substandard_eventual_queryMeanLower
    (p : ℕ → ℝ) (hpos : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (nhds (0 : ℝ)))
    (A B : ℝ) (k : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ hp0 : 0 ≤ p n, ∀ hp1 : p n ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
      ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
      ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  have hcutpos : 0 < min (1 : ℝ) (1 / (2 * A)) := lt_min (by norm_num) (by positivity)
  have hcut : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n < min (1 : ℝ) (1 / (2 * A)) :=
    hnp.eventually (Iio_mem_nhds hcutpos)
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    1 (1 / 6) B (1 / 2) k (by norm_num) (by norm_num) hB (by norm_num),
    hpos, hcut, eventually_ge_atTop (2 : ℕ)] with n hsource hp hsmall hn
  intro hp0 hp1 π z m hm
  let N : ℝ := n
  let L : ℝ := Real.log N
  let d : ℝ := p n * (1 - p n) ^ n
  have hN1 : 1 < N := by dsimp only [N]; exact_mod_cast (show 1 < n by omega)
  have hN : 0 < N := by linarith
  have hL : 0 < L := Real.log_pos hN1
  have hnp1 : N * p n ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hnpA : N * p n ≤ 1 / (2 * A) := hsmall.le.trans (min_le_right _ _)
  have hpN : p n ≤ 1 / N := by
    apply (le_div_iff₀ hN).2
    nlinarith only [hnp1]
  have hpLt : p n < 1 := hpN.trans_lt ((div_lt_one hN).mpr hN1)
  have hq : 0 < 1 - p n := sub_pos.mpr hpLt
  have hsrc : p n ≤ (1 : ℝ) * N ^ (-(2 / 3 : ℝ) - (1 / 6 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num : (-1 : ℝ) ≤ -(2 / 3 : ℝ) - (1 / 6 : ℝ))
    rw [Real.rpow_neg_one] at hh
    have hh' : 1 / N ≤ N ^ (-(2 / 3 : ℝ) - (1 / 6 : ℝ)) := by simpa only [one_div] using hh
    simpa only [one_mul] using hpN.trans hh'
  have hS : min (Real.log N) (Real.log (1 / ((p n) ^ 3 * N ^ 2))) = L :=
    substandard_principalLog_eq hN hp hnp1
  have hqle : 1 - p n ≤ 1 := by linarith
  have hqpow : (1 - p n) ^ n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hq.le hqle n
  have hd : 0 < d := mul_pos hp (pow_pos hq n)
  have hdle : d ≤ p n := by
    simpa only [d, mul_one] using mul_le_mul_of_nonneg_left hqpow hp.le
  have hscale : A * N * p n ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * A by positivity)).1 hnpA
    nlinarith only [hh]
  have hReal : A * N * L ≤ (1 - (1 / 2 : ℝ)) * L / d := by
    apply (le_div_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left hdle (mul_nonneg (mul_nonneg hA.le hN.le) hL.le)
    have hh' := mul_le_mul_of_nonneg_right hscale hL.le
    nlinarith only [hh, hh']
  have hbound := hsource (p n) hp hsrc hp1 π z m hm
  rw [hS] at hbound
  exact (ENNReal.ofReal_le_ofReal hReal).trans hbound

/-- Superstandard rates np→infinity inside the source small-rate envelope
exceed every fixed n logn multiple for the actual initialized query-index mean.
Larger mutation regimes are a separate source obligation. -/
theorem mutationBased_superstandard_smallRate_eventual_queryMeanLower
    (p : ℕ → ℝ) (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (hsrc : ∀ᶠ n : ℕ in atTop, p n ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps))
    (A B : ℝ) (k : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ hp0 : 0 ≤ p n, ∀ hp1 : p n ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
      ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
      ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  let gamma : ℝ := min 1 (3 * eps) / 2
  have hg : 0 < gamma := div_pos (lt_min (by norm_num) (by linarith)) (by norm_num)
  have hT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hAbs : ∀ᶠ n : ℕ in atTop, 3 * |Real.log C| ≤ gamma * Real.log (n : ℝ) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (3 * |Real.log C| / gamma))] with n hn
    simpa only [mul_comm] using (div_le_iff₀ hg).1 hn
  have hDecay : Tendsto (fun n : ℕ => ((n : ℝ) * p n) * Real.exp (-((n : ℝ) * p n)))
      atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 (by norm_num)).comp hnp
    simpa only [Function.comp_def, Real.rpow_one, neg_one_mul] using hh
  have hCut : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * p n) * Real.exp (-((n : ℝ) * p n)) < gamma / (2 * A) :=
    hDecay.eventually (Iio_mem_nhds (div_pos hg (by positivity)))
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    C eps B (1 / 2) k hC heps hB (by norm_num), hsrc, hAbs, hCut,
    hnp.eventually (eventually_gt_atTop (0 : ℝ)), hT.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with n hsource hsrcn hAn hCn hxn hLn hn
  intro hp0 hp1 π z m hm
  let N : ℝ := n
  let L : ℝ := Real.log N
  let S : ℝ := min L (Real.log (1 / ((p n) ^ 3 * N ^ 2)))
  let d : ℝ := p n * (1 - p n) ^ n
  have hN1 : 1 < N := by dsimp only [N]; exact_mod_cast (show 1 < n by omega)
  have hN : 0 < N := by linarith
  have hL : 0 < L := by linarith only [hLn]
  have hx : 0 < N * p n := hxn
  have hp : 0 < p n := (mul_pos_iff_of_pos_left hN).mp hx
  have hS : gamma * L ≤ S := sourcePrincipalLog_lower hN1 hp hC hsrcn
    (by dsimp only [gamma]; linarith [min_le_left (1 : ℝ) (3 * eps)])
    (by dsimp only [gamma]; linarith [min_le_right (1 : ℝ) (3 * eps)]) hAn
  have hSpos : 0 < S := lt_of_lt_of_le (mul_pos hg hL) hS
  have hpLt : p n < 1 := by
    by_contra hnot
    have heq : p n = 1 := le_antisymm hp1 (le_of_not_gt hnot)
    have hbad : S ≤ -2 * L := by
      calc
        S ≤ Real.log (1 / ((p n) ^ 3 * N ^ 2)) := min_le_right _ _
        _ = -2 * L := by
          rw [heq, one_pow, one_mul, one_div, Real.log_inv, Real.log_pow]
          dsimp only [L]
          norm_num
    linarith only [hbad, hSpos, hL]
  have hq : 0 < 1 - p n := sub_pos.mpr hpLt
  have hbase : 1 - p n ≤ Real.exp (-(p n)) := by
    have hh := Real.add_one_le_exp (-(p n))
    linarith only [hh]
  have hqpow : (1 - p n) ^ n ≤ Real.exp (-(N * p n)) := by
    calc
      _ ≤ Real.exp (-(p n)) ^ n := pow_le_pow_left₀ hq.le hbase n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [N]; ring
  have hCoeff : A * (N * p n) * (1 - p n) ^ n ≤ gamma / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * A by positivity)).1 hCn
    have hh' := mul_le_mul_of_nonneg_left hqpow (mul_nonneg hA.le hx.le)
    nlinarith only [hh, hh']
  have hd : 0 < d := mul_pos hp (pow_pos hq n)
  have hReal : A * N * L ≤ (1 - (1 / 2 : ℝ)) * S / d := by
    apply (le_div_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_right hCoeff hL.le
    dsimp only [d]
    nlinarith only [hh, hS]
  have hbound := hsource (p n) hp hsrcn hp1 π z m hm
  exact (ENNReal.ofReal_le_ofReal hReal).trans hbound


/-- The full superstandard clause of source C6.6 for the actual initialized
history-query mean. Regimes may alternate arbitrarily; the source MB rate
restriction is retained and all policy/target/sample-size cutoffs are uniform. -/
theorem mutationBased_superstandard_eventual_queryMeanLower
    (p : ℕ → ℝ) (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (A B : ℝ) (k : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ hp0 : 0 ≤ p n, p n ≤ 1 / 2 → ∀ hp1 : p n ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
        ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
        ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ≤
          ∫⁻ path : ℕ → BitString n,
            transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
              ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  let r : ℕ → ℝ := fun n => min (p n) ((n : ℝ) ^ (-(3 / 4 : ℝ)))
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hcutnp : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop atTop := by
    refine hroot.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    symm
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hN]; norm_num
  have hrnp : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hnp.eventually (eventually_ge_atTop b),
      hcutnp.eventually (eventually_ge_atTop b)] with n hn hc
    dsimp only [r]
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    exact le_min hn hc
  have hrsrc : ∀ᶠ n : ℕ in atTop, r n ≤ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ) - (1 / 12 : ℝ)) := by
    filter_upwards [] with n
    have he : -(2 / 3 : ℝ) - (1 / 12 : ℝ) = -(3 / 4 : ℝ) := by norm_num
    simpa only [one_mul, he] using min_le_right (p n) ((n : ℝ) ^ (-(3 / 4 : ℝ)))
  have hAge : ∀ᶠ n : ℕ in atTop, 2 * A ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (2 * A))
  filter_upwards [mutationBased_superstandard_smallRate_eventual_queryMeanLower
      r 1 (1 / 12) (by norm_num) (by norm_num) hrnp hrsrc A B k hA hB,
    mutationBased_largeRate_eventual_queryMeanLower B k, hAge,
    eventually_ge_atTop (2 : ℕ)] with n hs hl hAn hn
  intro hp0 hpHalf hp1 π z m hm
  by_cases hc : p n ≤ (n : ℝ) ^ (-(3 / 4 : ℝ))
  · have hr : r n = p n := min_eq_left hc
    have hb := hs (by simpa only [hr] using hp0) (by simpa only [hr] using hp1) π z m hm
    simpa only [hr] using hb
  · have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hh := Real.log_le_sub_one_of_pos hN
      linarith only [hh]
    have hcubic : A * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hA.le hN.le)
      have h2 := mul_le_mul_of_nonneg_right hAn (sq_nonneg (n : ℝ))
      nlinarith only [h1, h2]
    exact (ENNReal.ofReal_le_ofReal hcubic).trans
      (hl (p n) hp0 hpHalf hp1 (le_of_lt (lt_of_not_ge hc)) π z m hm)

open scoped Classical

/-- Source T3.1 tiny-rate clause: actual affine uniform means dominate every
polynomial when the mutation rate is little-o of every inverse power. -/
theorem onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean
    (p : ℕ → ℝ) (hdom : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n < 1)
    (htiny : ∀ C : ℝ, 0 < C → Asymptotics.IsLittleO atTop p
      (fun n : ℕ => (n : ℝ)^(-C)))
    (K D : ℝ) (hK : 0 < K) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Fin n → ℝ), (∀ i, w i ≠ 0) → ∀ b : ℝ,
      ENNReal.ofReal (K * (n : ℝ)^D) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (p n) (fun y => linearFitness w y + b))
            (finiteGlobalMaximizers (fun y => linearFitness w y + b)) x := by
  have hlim : Tendsto (fun n : ℕ => p n * (n : ℝ)^D) atTop (nhds (0 : ℝ)) := by
    have hh := (htiny D hD).tendsto_div_nhds_zero
    apply hh.congr'
    filter_upwards [] with n
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    simp only [div_eq_mul_inv, inv_inv]
  have hcut : ∀ᶠ n : ℕ in atTop, p n * (n : ℝ)^D < 1 / (2*K) :=
    hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2*K)))
  filter_upwards [hdom, hcut, eventually_ge_atTop (1 : ℕ)] with n hd hs hn
  intro w hw b
  have hpow : (2 : ℝ) ≤ (2 : ℝ)^n := by
    calc
      _ = (2 : ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have hinv : 1 / (2 : ℝ)^n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpow
  have hcoeff : (1/2 : ℝ) ≤ 1 - 1 / (2 : ℝ)^n := by linarith only [hinv]
  have hscale : K * (p n * (n : ℝ)^D) ≤ 1/2 := by
    have hh := (lt_div_iff₀ (show 0 < 2*K by positivity)).1 hs
    nlinarith only [hh]
  have hreal : K * (n : ℝ)^D ≤ (1 - 1 / (2 : ℝ)^n) / p n := by
    apply (le_div_iff₀ hd.1).2
    nlinarith only [hscale, hcoeff]
  exact (ENNReal.ofReal_le_ofReal hreal).trans
    (onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate hd.1 hd.2 w hw b)

/-- Source T3.1 large-rate clause, including rates crossing one half infinitely
 often; actual affine uniform means dominate every real polynomial scale. -/
theorem onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean
    (p : ℕ → ℝ) (hdom : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n < 1)
    (hlarge : Tendsto (fun n : ℕ => (n : ℝ) * p n / Real.log (n : ℝ)) atTop atTop)
    (K D : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Fin n → ℝ), (∀ i, w i ≠ 0) → ∀ b : ℝ,
      ENNReal.ofReal (K * (n : ℝ)^D) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (p n) (fun y => linearFitness w y + b))
            (finiteGlobalMaximizers (fun y => linearFitness w y + b)) x := by
  have hHigh : ∀ᶠ n : ℕ in atTop, K * (n : ℝ)^D ≤ (4/3 : ℝ)^n / 2 := by
    let a : ℝ := Real.log (4/3 : ℝ)
    have ha : 0 < a := Real.log_pos (by norm_num)
    have hdec : Tendsto (fun n : ℕ => K * (n : ℝ)^D * Real.exp (-a * (n : ℝ)))
        atTop (nhds (0 : ℝ)) := by
      have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D a ha).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
      simpa only [Function.comp_def, mul_zero, mul_assoc] using hh.const_mul K
    filter_upwards [hdec.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
    have he : -a * (n : ℝ) = -(a * (n : ℝ)) := by ring
    have hh : K * (n : ℝ)^D / Real.exp (a * (n : ℝ)) < 1/2 := by
      simpa only [he, Real.exp_neg, div_eq_mul_inv] using hn
    have hm := (div_lt_iff₀ (Real.exp_pos (a * (n : ℝ)))).1 hh
    have hpow : Real.exp (a * (n : ℝ)) = (4/3 : ℝ)^n := by
      rw [mul_comm, Real.exp_nat_mul]
      dsimp only [a]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4/3)]
    rw [hpow] at hm
    linarith only [hm]
  have hNK : ∀ᶠ n : ℕ in atTop, 2*K ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (2*K))
  filter_upwards [hdom, hlarge.eventually (eventually_ge_atTop (D+1)), hHigh, hNK,
    eventually_ge_atTop (2 : ℕ)] with n hd hlargeN hhigh hnk hn
  intro w hw b
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLN : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  by_cases hpHalf : p n ≤ 1/2
  · have hrate : (D+1) * Real.log (n : ℝ) ≤ (n : ℝ) * p n := (le_div_iff₀ hLN).1 hlargeN
    have hbase : 1-p n ≤ Real.exp (-(p n)) := Real.one_sub_le_exp_neg (p n)
    have hqpow : (1-p n)^n ≤ Real.exp (-((n : ℝ)*p n)) := by
      calc
        _ ≤ Real.exp (-(p n))^n :=
          pow_le_pow_left₀ (by linarith only [hpHalf] : 0 ≤ 1-p n) hbase n
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hExp : Real.exp (-((n : ℝ)*p n)) ≤ Real.exp (-((D+1)*Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg hrate)
    have hcancel : (n : ℝ)^D * Real.exp (-((D+1)*Real.log (n : ℝ))) = 1/(n : ℝ) := by
      rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
      have he : Real.log (n : ℝ)*D + -((D+1)*Real.log (n : ℝ)) = -Real.log (n : ℝ) := by ring
      rw [he, Real.exp_neg, Real.exp_log hN, one_div]
    have hscale : K * (n : ℝ)^D * (1-p n)^n ≤ 1/2 := by
      calc
        _ ≤ K * (n : ℝ)^D * Real.exp (-((n : ℝ)*p n)) :=
          mul_le_mul_of_nonneg_left hqpow (by positivity)
        _ ≤ K * (n : ℝ)^D * Real.exp (-((D+1)*Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = K/(n : ℝ) := by rw [mul_assoc, hcancel]; ring
        _ ≤ _ := (div_le_iff₀ hN).2 (by nlinarith only [hnk])
    have hpow : (2 : ℝ) ≤ (2 : ℝ)^n := by
      calc
        _ = (2 : ℝ)^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 1 ≤ n by omega)
    have hinv : 1/(2 : ℝ)^n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpow
    have hcoeff : (1/2 : ℝ) ≤ 1-1/(2 : ℝ)^n := by linarith only [hinv]
    have hq : 0 < (1-p n)^n := pow_pos (sub_pos.mpr hd.2) n
    have hreal : K * (n : ℝ)^D ≤ (1-1/(2 : ℝ)^n)/(1-p n)^n := by
      apply (le_div_iff₀ hq).2
      linarith only [hscale, hcoeff]
    exact (ENNReal.ofReal_le_ofReal hreal).trans
      (onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival hd.1 hpHalf w hw b)
  · exact (ENNReal.ofReal_le_ofReal hhigh).trans
      (onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower hn (lt_of_not_ge hpHalf) hd.2 w hw b)

end ECRuntime
