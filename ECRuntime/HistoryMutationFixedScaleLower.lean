import ECRuntime.HistoryMutationSourceAsymptotics

open scoped BigOperators
open Filter MeasureTheory
namespace ECRuntime

private theorem fixedScale_principalLog_eq {N c : ℝ} (hN : 0 < N) (hc : 0 < c) :
    min (Real.log N) (Real.log (1 / ((c / N) ^ 3 * N ^ 2))) =
      Real.log N - 3 * Real.log (max c 1) := by
  have hratio : 1 / ((c / N) ^ 3 * N ^ 2) = N / c ^ 3 := by
    field_simp [hN.ne', hc.ne']
  have hQ : Real.log (1 / ((c / N) ^ 3 * N ^ 2)) = Real.log N - 3 * Real.log c := by
    rw [hratio, Real.log_div hN.ne' (pow_ne_zero 3 hc.ne'), Real.log_pow]
    norm_num
  rw [hQ]
  by_cases hc1 : c ≤ 1
  · have hlogc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
    rw [min_eq_left (by linarith), max_eq_right hc1, Real.log_one]
    ring
  · have hc1' : 1 ≤ c := le_of_lt (lt_of_not_ge hc1)
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1'
    rw [min_eq_right (by linarith), max_eq_left hc1']

/-- Fixed-scale clause of source Corollary6.6 for every positive c, on the
genuine initialized Algorithm2 query-index mean and a polynomial sample budget. -/
theorem mutationBased_fixedScale_eventual_queryMeanLower
    (c B theta : ℝ) (k : ℕ) (hc : 0 < c) (hB : 0 < B) (htheta : 0 < theta) :
    ∀ᶠ n : ℕ in atTop, ∀ hp1 : c / (n : ℝ) ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
      ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
      ENNReal.ofReal ((1 - theta) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π
            (div_nonneg hc.le (Nat.cast_nonneg n)) hp1 m := by
  let eta : ℝ := min theta 1 / 8
  let A : ℝ := Real.exp c / c
  let D : ℝ := 3 * Real.log (max c 1)
  have heta : 0 < eta := div_pos (lt_min htheta (by norm_num)) (by norm_num)
  have heta8 : eta ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hetat : 8 * eta ≤ theta := by dsimp only [eta]; linarith [min_le_left theta 1]
  have hfac : 0 < 1 - eta := by linarith
  have hA : 0 < A := div_pos (Real.exp_pos c) hc
  have hPow : Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ n)
      atTop (nhds (Real.exp (-c))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-c)
  have hCoef : Tendsto (fun n : ℕ => 1 / (c * (1 - c / (n : ℝ)) ^ n))
      atTop (nhds A) := by
    have hh := (hPow.const_mul c).inv₀ (mul_ne_zero hc.ne' (Real.exp_ne_zero (-c)))
    simpa only [A, one_div, mul_inv_rev, Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm, one_mul] using hh
  have hgap : (1 - eta) * A < A := by nlinarith [mul_pos heta hA]
  have hAn : ∀ᶠ n : ℕ in atTop, (1 - eta) * A ≤ 1 / (c * (1 - c / (n : ℝ)) ^ n) :=
    (hCoef.eventually (Ioi_mem_nhds hgap)).mono (fun _ h => h.le)
  have hLoss : ∀ᶠ n : ℕ in atTop, D ≤ eta * Real.log (n : ℝ) := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (D / eta))] with n hn
    simpa only [Function.comp_def, mul_comm] using (div_le_iff₀ heta).1 hn
  have hlarge : ∀ᶠ n : ℕ in atTop, max c 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop (max c 1))
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    c (1 / 6) B eta k hc (by norm_num) hB heta, hAn, hLoss, hlarge] with n hmean hcoef hloss hn
  intro hp1 π z m hm
  let N : ℝ := n
  let L : ℝ := Real.log N
  let S : ℝ := min L (Real.log (1 / ((c / N) ^ 3 * N ^ 2)))
  let Q : ℝ := 1 / (c * (1 - c / N) ^ n)
  have hN1 : 1 < N := lt_of_le_of_lt (le_max_right _ _) hn
  have hNc : c < N := lt_of_le_of_lt (le_max_left _ _) hn
  have hN : 0 < N := by linarith
  have hL : 0 < L := Real.log_pos hN1
  have hp0 : 0 < c / N := div_pos hc hN
  have hpLt : c / N < 1 := (div_lt_one hN).mpr hNc
  have hsrc : c / N ≤ c * N ^ (-(2 / 3 : ℝ) - (1 / 6 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num : (-1 : ℝ) ≤ -(2 / 3 : ℝ) - (1 / 6 : ℝ))
    rw [Real.rpow_neg_one] at hh
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh hc.le
  have hSid : S = L - D := fixedScale_principalLog_eq hN hc
  have hS : (1 - eta) * L ≤ S := by rw [hSid]; nlinarith only [hloss]
  have hS0 : 0 ≤ S := (mul_nonneg hfac.le hL.le).trans hS
  have hQ0 : 0 ≤ Q := one_div_nonneg.mpr (mul_nonneg hc.le (pow_nonneg (sub_pos.mpr hpLt).le n))
  have hprod : ((1 - eta) * L) * ((1 - eta) * A) ≤ S * Q :=
    mul_le_mul hS hcoef (mul_nonneg hfac.le hA.le) hS0
  have hprod' := mul_le_mul_of_nonneg_left hprod (mul_nonneg hfac.le hN.le)
  have hcube : 1 - theta ≤ (1 - eta) ^ 3 := by
    have hh : 0 ≤ eta ^ 2 * (3 - eta) := mul_nonneg (sq_nonneg eta) (by linarith)
    nlinarith
  have hcube' := mul_le_mul_of_nonneg_right hcube (mul_nonneg (mul_nonneg hA.le hN.le) hL.le)
  have hScalar : (1 - theta) * A * N * L ≤ (1 - eta) * S / ((c / N) * (1 - c / N) ^ n) := by
    have hid : (1 - eta) * S / ((c / N) * (1 - c / N) ^ n) =
        ((1 - eta) * N) * (S * Q) := by
      dsimp only [Q]
      field_simp [hN.ne', hc.ne', pow_ne_zero n (sub_pos.mpr hpLt).ne']
    rw [hid]
    nlinarith only [hprod', hcube']
  exact (ENNReal.ofReal_le_ofReal hScalar).trans (hmean (c / N) hp0 hsrc hp1 π z m hm)

open scoped Classical

/-- Source fixed-scale lower bound for the actual single-parent EA on every
nonzero affine objective, with one uniformly sampled initial point. -/
theorem onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower
    (c theta : ℝ) (hc : 0 < c) (htheta : 0 < theta) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Fin n → ℝ, (∀ i, w i ≠ 0) → ∀ b : ℝ,
      ENNReal.ofReal ((1-theta)*(Real.exp c/c)*(n : ℝ)*Real.log (n : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (c/(n : ℝ)) (fun y => linearFitness w y+b))
            (finiteGlobalMaximizers (fun y => linearFitness w y+b)) x := by
  classical
  have hlarge : ∀ᶠ n : ℕ in atTop, max (2*c) 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop (max (2*c) 1))
  filter_upwards [mutationBased_fixedScale_eventual_queryMeanLower
    c 1 theta 0 hc (by norm_num) htheta, hlarge] with n hmean hn
  intro w hw b
  have hN1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hN : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hN1
  have h2c : 2*c < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hp0 : 0 ≤ c/(n : ℝ) := div_nonneg hc.le hN.le
  have hpHalf : c/(n : ℝ) ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
  have hp1 : c/(n : ℝ) ≤ 1 := by linarith
  have hmin := hmean hp1 (minimumCountHistoryPolicy n) (allZeros n) 0 (by norm_num)
  rw [minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime hp0 hpHalf] at hmin
  obtain ⟨e, _, _, _, _, htarget⟩ := onePlusOne_affine_normalization w hw b
  let z : BitString n := e.symm (allOnes n)
  have ht : finiteGlobalMaximizers (fun y => linearFitness w y+b) = ({z} : Set (BitString n)) := by
    ext x
    rw [htarget x, Set.mem_singleton_iff]
    constructor
    · intro hx
      apply e.injective
      simpa only [z, Equiv.apply_symm_apply] using hx
    · intro hx
      rw [hx]
      exact e.apply_symm_apply (allOnes n)
  have hcomp := minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean
    hp0 hpHalf (fun y => linearFitness w y+b) z
  calc
    _ ≤ ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition (c/(n : ℝ))
          (fun y : BitString n => -(oneCount y : ℝ))) {allZeros n} x := hmin
    _ ≤ ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition (c/(n : ℝ))
          (fun y => linearFitness w y+b)) ({z} : Set (BitString n)) x := hcomp
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact (runtimeSup_congr_target _ _ _ ht x).symm

private theorem uniformRate_reciprocal_lower {n : ℕ} {p : ℝ}
    (hn : 0 < (n : ℝ)) (hp : 0 < p) (hp1 : p < 1) :
    Real.exp 1*(n : ℝ) ≤ 1/(p*(1-p)^n) := by
  have hpow : (1-p)^n ≤ Real.exp (-((n : ℝ)*p)) := by
    calc
      _ ≤ Real.exp (-p)^n := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hden : ((n : ℝ)*p)*(1-p)^n ≤ Real.exp (-1) :=
    (mul_le_mul_of_nonneg_left hpow (mul_pos hn hp).le).trans
      (Real.mul_exp_neg_le_exp_neg_one ((n : ℝ)*p))
  have hprod : (Real.exp 1*(n : ℝ))*(p*(1-p)^n) ≤ 1 := by
    calc
      _ = Real.exp 1*(((n : ℝ)*p)*(1-p)^n) := by ring
      _ ≤ Real.exp 1*Real.exp (-1) := mul_le_mul_of_nonneg_left hden (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  exact (le_div_iff₀ (mul_pos hp (pow_pos (sub_pos.mpr hp1) n))).mpr hprod

private theorem uniformRate_principalLog_small {N p eta : ℝ}
    (hN : 0 < N) (hp : 0 < p) (hL : 1 ≤ Real.log N)
    (hs : N*p ≤ 2*Real.log N)
    (hloss : 3*Real.log (2*Real.log N) ≤ eta*Real.log N) :
    (1-eta)*Real.log N ≤ min (Real.log N) (Real.log (1/(p^3*N^2))) := by
  have hdiv : (N*p)/N = p := by field_simp [hN.ne']
  have hid := fixedScale_principalLog_eq (N := N) (c := N*p) hN (mul_pos hN hp)
  rw [hdiv] at hid
  have hmax : max (N*p) 1 ≤ 2*Real.log N := max_le hs (by linarith only [hL])
  have hlog : Real.log (max (N*p) 1) ≤ Real.log (2*Real.log N) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax
  rw [hid]
  nlinarith only [hloss,hlog]

private theorem uniformRate_principalLog_envelope {N p : ℝ}
    (hN : 1 < N) (hp : 0 < p) (hrate : p ≤ N^(-(3/4 : ℝ))) :
    Real.log N/4 ≤ min (Real.log N) (Real.log (1/(p^3*N^2))) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlp := Real.log_le_log hp hrate
  rw [Real.log_rpow hN0] at hlp
  have hQ : Real.log (1/(p^3*N^2)) = -3*Real.log p-2*Real.log N := by
    rw [one_div,Real.log_inv,Real.log_mul (pow_ne_zero 3 hp.ne')
      (pow_ne_zero 2 hN0.ne'),Real.log_pow,Real.log_pow]
    ring
  apply le_min
  · linarith only [hL]
  · rw [hQ]; nlinarith only [hlp]

private theorem uniformRate_reciprocal_large {n : ℕ} {p : ℝ}
    (hN : 0 < (n : ℝ)) (hp0 : 0 < p) (hp1 : p < 1)
    (hs : 2*Real.log (n : ℝ) ≤ (n : ℝ)*p) :
    (n : ℝ)^2 ≤ 1/(p*(1-p)^n) := by
  have hq : 0 ≤ 1-p := (sub_pos.mpr hp1).le
  have hpow : (1-p)^n ≤ Real.exp (-((n : ℝ)*p)) := by
    calc
      _ ≤ Real.exp (-p)^n := pow_le_pow_left₀ hq (Real.one_sub_le_exp_neg p) n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp : Real.exp (-((n : ℝ)*p)) ≤ 1/(n : ℝ)^2 := by
    calc
      _ ≤ Real.exp (-(2*Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hs)
      _ = _ := by
        rw [Real.exp_neg]
        have he : Real.exp (2*Real.log (n : ℝ)) = (n : ℝ)^2 := by
          simpa only [Nat.cast_ofNat,Real.exp_log hN] using (Real.exp_nat_mul (Real.log (n : ℝ)) 2)
        rw [he]
        simp only [one_div]
  have hd : 0 < p*(1-p)^n := mul_pos hp0 (pow_pos (sub_pos.mpr hp1) n)
  have hdle : p*(1-p)^n ≤ 1/(n : ℝ)^2 :=
    ((mul_le_mul_of_nonneg_right hp1.le (pow_nonneg hq n)).trans
      (by simpa only [one_mul] using hpow.trans hexp))
  apply (le_div_iff₀ hd).2
  have hm := mul_le_mul_of_nonneg_left hdle (sq_nonneg (n : ℝ))
  have he : (n : ℝ)^2*(1/(n : ℝ)^2) = 1 := by field_simp [hN.ne']
  rwa [he] at hm

private theorem uniformRate_sourceScalar_lower {n : ℕ} {p eta theta : ℝ}
    (hn : 1 < (n : ℝ)) (hNbig : 8*Real.exp 1 ≤ (n : ℝ))
    (hp : 0 < p) (hp1 : p < 1) (hrate : p ≤ (n : ℝ)^(-(3/4 : ℝ)))
    (hL : 1 ≤ Real.log (n : ℝ)) (heta4 : eta ≤ 1/4)
    (hbudget : 1-theta ≤ (1-eta)^2)
    (hloss : 3*Real.log (2*Real.log (n : ℝ)) ≤ eta*Real.log (n : ℝ))
    (htheta : 0 < theta) :
    (1-theta)*Real.exp 1*(n : ℝ)*Real.log (n : ℝ) ≤
      (1-eta)*min (Real.log (n : ℝ)) (Real.log (1/(p^3*(n : ℝ)^2)))/(p*(1-p)^n) := by
  let N : ℝ := n
  let L : ℝ := Real.log N
  let S : ℝ := min L (Real.log (1/(p^3*N^2)))
  let d : ℝ := p*(1-p)^n
  have hN : 0 < N := lt_trans zero_lt_one hn
  have hL0 : 0 < L := by dsimp only [L]; exact Real.log_pos hn
  have hf : 0 < 1-eta := by linarith only [heta4]
  have hd : 0 < d := mul_pos hp (pow_pos (sub_pos.mpr hp1) n)
  have hS0 : 0 ≤ S := (div_nonneg hL0.le (by norm_num)).trans (uniformRate_principalLog_envelope hn hp hrate)
  by_cases hs : N*p ≤ 2*L
  · have hS : (1-eta)*L ≤ S := uniformRate_principalLog_small hN hp hL hs hloss
    have hc : Real.exp 1*N ≤ 1/d := uniformRate_reciprocal_lower hN hp hp1
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hS hf.le) hc
      (mul_nonneg (Real.exp_pos 1).le hN.le) (mul_nonneg hf.le hS0)
    have hb := mul_le_mul_of_nonneg_right hbudget (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN.le) hL0.le)
    change (1-theta)*Real.exp 1*N*L ≤ (1-eta)*S/d
    rw [div_eq_mul_inv]
    change (1-theta)*Real.exp 1*N*L ≤ (1-eta)*S*d⁻¹
    have he : 1/d = d⁻¹ := one_div d
    rw [he] at hprod
    nlinarith only [hprod,hb]
  · have hS : L/4 ≤ S := uniformRate_principalLog_envelope hn hp hrate
    have hc : N^2 ≤ 1/d := uniformRate_reciprocal_large hN hp hp1 (le_of_lt (lt_of_not_ge hs))
    have hSL : L/8 ≤ (1-eta)*S := by
      have hh := mul_le_mul (show (1/2 : ℝ) ≤ 1-eta by linarith only [heta4])
        hS (div_nonneg hL0.le (by norm_num)) hf.le
      nlinarith only [hh]
    have hprod := mul_le_mul hSL hc (sq_nonneg N) (mul_nonneg hf.le hS0)
    have hbig := mul_le_mul_of_nonneg_right hNbig (mul_nonneg hN.le hL0.le)
    have htarget := mul_le_mul_of_nonneg_right (show 1-theta ≤ (1 : ℝ) by linarith only [htheta])
      (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN.le) hL0.le)
    change (1-theta)*Real.exp 1*N*L ≤ (1-eta)*S/d
    rw [div_eq_mul_inv]
    have he : 1/d = d⁻¹ := one_div d
    rw [he] at hprod
    nlinarith only [hprod,hbig,htarget]

/-- Uniform leading-order optimality lower bound for every actual mutation-based
history policy with a polynomial number of uniform initial queries. -/
theorem mutationBased_uniformRate_eventual_optimalMeanLower
    (B theta : ℝ) (k : ℕ) (hB : 0 < B) (htheta : 0 < theta) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, ∀ hp0 : 0 < p, ∀ hpHalf : p ≤ 1/2,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
      ((m+1 : ℕ) : ℝ) ≤ B*(n : ℝ)^k →
      ENNReal.ofReal ((1-theta)*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0.le (by linarith : p ≤ 1) m := by
  let eta : ℝ := min theta 1 / 4
  have heta : 0 < eta := div_pos (lt_min htheta (by norm_num)) (by norm_num)
  have heta4 : eta ≤ 1/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hetat : 4*eta ≤ theta := by dsimp only [eta]; linarith only [min_le_left theta 1]
  have hbudget : 1-theta ≤ (1-eta)^2 := by nlinarith only [sq_nonneg eta,hetat,heta]
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLone : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := hLog.eventually (eventually_ge_atTop 1)
  have hInv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hLog
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))/Real.log (n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog
  have hLossLimit : Tendsto (fun n : ℕ => 3*Real.log (2*Real.log (n : ℝ))/Real.log (n : ℝ))
      atTop (nhds (0 : ℝ)) := by
    have hh := (hLL.add (hInv.const_mul (Real.log 2))).const_mul 3
    have hh0 : Tendsto (fun n : ℕ => 3*(Real.log (Real.log (n : ℝ))/Real.log (n : ℝ)+
        Real.log 2*(Real.log (n : ℝ))⁻¹)) atTop (nhds (0 : ℝ)) := by
      simpa only [mul_zero,zero_add] using hh
    apply hh0.congr'
    filter_upwards [hLone] with n hn
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (ne_of_gt (by linarith only [hn] : 0 < Real.log (n : ℝ)))]
    ring
  have hLoss : ∀ᶠ n : ℕ in atTop, 3*Real.log (2*Real.log (n : ℝ)) ≤ eta*Real.log (n : ℝ) := by
    filter_upwards [hLossLimit.eventually (Iio_mem_nhds heta),hLone] with n hn hL
    exact ((div_lt_iff₀ (by linarith only [hL] : 0 < Real.log (n : ℝ))).1 hn).le
  have hNbig : ∀ᶠ n : ℕ in atTop, 8*Real.exp 1 ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (8*Real.exp 1))
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    1 (1/12) B eta k (by norm_num) (by norm_num) hB heta,
    mutationBased_largeRate_eventual_queryMeanLower B k,
    hLone,hLoss,hNbig,eventually_ge_atTop (2 : ℕ)] with n hsource hcubic hL hloss hbig hn
  intro p hp0 hpHalf π z m hm
  have hN1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hN : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hN1
  have hp1 : p ≤ 1 := by linarith only [hpHalf]
  have hpLt : p < 1 := by linarith only [hpHalf]
  by_cases hrate : p ≤ (n : ℝ)^(-(3/4 : ℝ))
  · have hsrc : p ≤ 1*(n : ℝ)^(-(2/3 : ℝ)-(1/12 : ℝ)) := by convert hrate using 1; norm_num
    have hs := uniformRate_sourceScalar_lower hN1 hbig hp0 hpLt hrate hL heta4 hbudget hloss htheta
    exact (ENNReal.ofReal_le_ofReal hs).trans (hsource p hp0 hsrc hp1 π z m hm)
  · have hscalar : (1-theta)*Real.exp 1*(n : ℝ)*Real.log (n : ℝ) ≤ (n : ℝ)^3/2 := by
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hN).trans (by linarith)
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hN1.le
      have heN : 2*Real.exp 1 ≤ (n : ℝ) := by linarith only [hbig,Real.exp_pos 1]
      have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Real.exp_pos 1).le hN.le)
      have h2 := mul_le_mul_of_nonneg_right heN (sq_nonneg (n : ℝ))
      have h3 := mul_le_mul_of_nonneg_right (show 1-theta ≤ (1 : ℝ) by linarith only [htheta])
        (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN.le) hlog0)
      nlinarith only [h1,h2,h3]
    exact (ENNReal.ofReal_le_ofReal hscalar).trans
      (hcubic p hp0.le hpHalf hp1 (le_of_lt (lt_of_not_ge hrate)) π z m hm)

/-- Uniform leading-order lower bound over all admissible rates for the actual
single-parent EA on individually nonzero signed affine objectives. -/
theorem onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower
    (theta : ℝ) (htheta : 0 < theta) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p < 1 →
      ∀ w : Fin n → ℝ, (∀ i, w i ≠ 0) → ∀ b : ℝ,
      ENNReal.ofReal ((1-theta)*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition p (fun y => linearFitness w y+b))
            (finiteGlobalMaximizers (fun y => linearFitness w y+b)) x := by
  classical
  have hHigh : ∀ᶠ n : ℕ in atTop, Real.exp 1*(n : ℝ)^2 ≤ (4/3 : ℝ)^n/2 := by
    let a : ℝ := Real.log (4/3 : ℝ)
    have ha : 0 < a := Real.log_pos (by norm_num)
    have hdec : Tendsto (fun n : ℕ => Real.exp 1*(n : ℝ)^2*Real.exp (-a*(n : ℝ))) atTop (nhds (0 : ℝ)) := by
      have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) a ha).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
      simpa only [Function.comp_def,Real.rpow_ofNat,mul_zero,mul_assoc] using hh.const_mul (Real.exp 1)
    filter_upwards [hdec.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
    have he : -a*(n : ℝ) = -(a*(n : ℝ)) := by ring
    have hh : Real.exp 1*(n : ℝ)^2/Real.exp (a*(n : ℝ)) < 1/2 := by
      simpa only [he,Real.exp_neg,div_eq_mul_inv] using hn
    have hm := (div_lt_iff₀ (Real.exp_pos (a*(n : ℝ)))).1 hh
    have hpow : Real.exp (a*(n : ℝ)) = (4/3 : ℝ)^n := by
      rw [mul_comm,Real.exp_nat_mul]
      dsimp only [a]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4/3)]
    rw [hpow] at hm
    linarith only [hm]
  filter_upwards [mutationBased_uniformRate_eventual_optimalMeanLower
    1 theta 0 (by norm_num) htheta,hHigh,eventually_ge_atTop (2 : ℕ)] with n hmb hhigh hn
  intro p hp0 hp1 w hw b
  have hN1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hN : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hN1
  by_cases hpHalf : p ≤ 1/2
  · have hmin := hmb p hp0 hpHalf (minimumCountHistoryPolicy n) (allZeros n) 0 (by norm_num)
    rw [minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime hp0.le hpHalf] at hmin
    obtain ⟨e,_,_,_,_,htarget⟩ := onePlusOne_affine_normalization w hw b
    let z : BitString n := e.symm (allOnes n)
    have ht : finiteGlobalMaximizers (fun y => linearFitness w y+b) = ({z} : Set (BitString n)) := by
      ext x
      rw [htarget x,Set.mem_singleton_iff]
      constructor
      · intro hx
        apply e.injective
        simpa only [z,Equiv.apply_symm_apply] using hx
      · intro hx
        rw [hx]
        exact e.apply_symm_apply (allOnes n)
    have hcomp := minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean
      hp0.le hpHalf (fun y => linearFitness w y+b) z
    refine (hmin.trans hcomp).trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact (runtimeSup_congr_target _ _ _ ht x).symm
  · have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hN).trans (by linarith)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hN1.le
    have hs : (1-theta)*Real.exp 1*(n : ℝ)*Real.log (n : ℝ) ≤ (4/3 : ℝ)^n/2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Real.exp_pos 1).le hN.le)
      have h2 := mul_le_mul_of_nonneg_right (show 1-theta ≤ (1 : ℝ) by linarith only [htheta])
        (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hN.le) hlog0)
      nlinarith only [h1,h2,hhigh]
    exact (ENNReal.ofReal_le_ofReal hs).trans
      (onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower hn (lt_of_not_ge hpHalf) hp1 w hw b)

end ECRuntime
