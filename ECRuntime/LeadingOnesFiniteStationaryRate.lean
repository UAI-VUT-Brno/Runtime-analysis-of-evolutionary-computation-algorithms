import ECRuntime.LeadingOnesOptimalRate

namespace ECRuntime

private noncomputable def finiteStationary (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) + 1) * p - 2 + (2 - p) * (1 - p) ^ n

private theorem finiteStationary_standard_neg (n : ℕ) (hn : 2 ≤ n) :
    finiteStationary n (1 / (n : ℝ)) < 0 := by
  let N : ℝ := n
  let m : ℕ := n - 1
  let q : ℝ := 1 - 1 / N
  have hn0 : 0 < n := by omega
  have hN0 : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hn0
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hm0Nat : 0 < m := by dsimp only [m]; omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0Nat
  have hmval : (m : ℝ) = N - 1 := by
    dsimp only [m, N]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hdiv0 : (0 : ℝ) < 1 / N := one_div_pos.mpr hN0
  have hdiv1 : (1 : ℝ) / N < 1 := (div_lt_one hN0).mpr (by linarith)
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hqeq : q = (m : ℝ) / N := by
    rw [hmval]
    dsimp only [q]
    field_simp [ne_of_gt hN0]
  have hqinverse : q⁻¹ = 1 + (m : ℝ)⁻¹ := by
    calc
      q⁻¹ = N / (m : ℝ) := by rw [hqeq, inv_div]
      _ = 1 + (m : ℝ)⁻¹ := by
        have hNm : N = (m : ℝ) + 1 := by linarith
        rw [hNm]
        field_simp [ne_of_gt hm0]
  have hbern := one_add_mul_le_pow (a := (m : ℝ)⁻¹)
    (show (-2 : ℝ) ≤ (m : ℝ)⁻¹ from le_trans (by norm_num) (inv_nonneg.mpr hm0.le)) m
  have hbern2 : (2 : ℝ) ≤ (1 + (m : ℝ)⁻¹) ^ m := by
    simpa only [mul_inv_cancel₀ (ne_of_gt hm0), one_add_one_eq_two] using hbern
  have hbernq : (2 : ℝ) ≤ (q⁻¹) ^ m := by rw [hqinverse]; exact hbern2
  have hmul := mul_le_mul_of_nonneg_right hbernq (pow_nonneg hq0.le m)
  rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hq0), one_pow] at hmul
  have hpow : q ^ m ≤ (1 / 2 : ℝ) := by linarith
  have hcoef : 0 ≤ 2 - 1 / N := by linarith
  have hprod := mul_le_mul_of_nonneg_left hpow hcoef
  have hinner : (2 - 1 / N) * q ^ m < 1 := lt_of_le_of_lt hprod (by linarith)
  have hmn : m + 1 = n := by dsimp only [m]; omega
  have hqn : q ^ n = q ^ m * q := by rw [← hmn, pow_succ]
  have hlinear : (N + 1) * (1 / N) - 2 = -q := by
    dsimp only [q]
    field_simp [ne_of_gt hN0]
    ring
  have hfactor : finiteStationary n (1 / (n : ℝ)) = q * ((2 - 1 / N) * q ^ m - 1) := by
    change (N + 1) * (1 / N) - 2 + (2 - 1 / N) * q ^ n = _
    rw [hlinear, hqn]
    ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg hq0 (sub_neg.mpr hinner)

private theorem finiteStationary_twiceStandard_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < finiteStationary n (2 / (n : ℝ)) := by
  let N : ℝ := n
  have hn0 : 0 < n := by omega
  have hN0 : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hn0
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hdiv : (2 : ℝ) / N ≤ 1 := (div_le_one hN0).mpr hN2
  have hbase : 0 ≤ 1 - 2 / N := by linarith
  have hcoef : 0 ≤ 2 - 2 / N := by linarith
  have hlinear : (N + 1) * (2 / N) - 2 = 2 / N := by field_simp [ne_of_gt hN0]; ring
  change 0 < (N + 1) * (2 / N) - 2 + (2 - 2 / N) * (1 - 2 / N) ^ n
  rw [hlinear]
  exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) hN0) (mul_nonneg hcoef (pow_nonneg hbase n))

/-- Every dimension at least two has an interior stationary fixed mutation
rate between 1/n and 2/n for the exact finite mean. Uniqueness, global
minimality and convergence are separate obligations. -/
theorem leadingOnes_fixedRate_finite_stationary_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 1 < (n : ℝ) * p ∧ (n : ℝ) * p < 2 ∧
      (((n : ℝ) + 1) * p - 2 + (2 - p) * (1 - p) ^ n = 0) ∧
      deriv (leadingOnesUniformExpectedRuntimeFormula n) p = 0 := by
  let N : ℝ := n
  let lo : ℝ := 1 / N
  let hi : ℝ := 2 / N
  have hn0 : 0 < n := by omega
  have hN0 : (0 : ℝ) < N := by dsimp only [N]; exact_mod_cast hn0
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hlo0 : 0 < lo := one_div_pos.mpr hN0
  have hhi1 : hi ≤ 1 := (div_le_one hN0).mpr hN2
  have hlohi : lo < hi := div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hN0
  have hnegative : finiteStationary n lo < 0 := finiteStationary_standard_neg n hn
  have hpositive : 0 < finiteStationary n hi := finiteStationary_twiceStandard_pos n hn
  have hcont : Continuous (finiteStationary n) := by unfold finiteStationary; fun_prop
  have himage : Set.Icc (finiteStationary n lo) (finiteStationary n hi) ⊆ finiteStationary n '' Set.Icc lo hi :=
    intermediate_value_Icc hlohi.le hcont.continuousOn
  obtain ⟨p, hp, hz⟩ := himage ⟨hnegative.le, hpositive.le⟩
  rcases Set.mem_Icc.mp hp with ⟨hpl, hph⟩
  have hlp : lo < p := by
    by_contra h
    have he : p = lo := le_antisymm (le_of_not_gt h) hpl
    have hz' : finiteStationary n lo = 0 := by simpa only [he] using hz
    linarith
  have hpu : p < hi := by
    by_contra h
    have he : p = hi := le_antisymm hph (le_of_not_gt h)
    have hz' : finiteStationary n hi = 0 := by simpa only [he] using hz
    linarith
  have hp0 : 0 < p := hlo0.trans hlp
  have hp1 : p < 1 := lt_of_lt_of_le hpu hhi1
  have hcancelLo : N * lo = 1 := by dsimp only [lo]; field_simp [ne_of_gt hN0]
  have hcancelHi : N * hi = 2 := by dsimp only [hi]; field_simp [ne_of_gt hN0]
  have hscaledLo : 1 < N * p := by
    have h := mul_lt_mul_of_pos_left hlp hN0
    rwa [hcancelLo] at h
  have hscaledHi : N * p < 2 := by
    have h := mul_lt_mul_of_pos_left hpu hN0
    rwa [hcancelHi] at h
  have hzero : ((n : ℝ) + 1) * p - 2 + (2 - p) * (1 - p) ^ n = 0 := hz
  have hderiv : deriv (leadingOnesUniformExpectedRuntimeFormula n) p = 0 := by
    have h := (leadingOnes_fixedRate_finite_hasDerivAt n (by omega) p hp0 hp1).deriv
    simpa only [hzero, zero_div] using h
  exact ⟨p, hp0, hp1, hscaledLo, hscaledHi, hzero, hderiv⟩

private noncomputable def finiteStationaryDeriv (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) + 1) - (1 - p) ^ n - (n : ℝ) * (2 - p) * (1 - p) ^ (n - 1)

private theorem finiteStationary_hasDerivAt (n : ℕ) (p : ℝ) :
    HasDerivAt (finiteStationary n) (finiteStationaryDeriv n p) p := by
  have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    convert (hasDerivAt_id p).const_sub (1 : ℝ) using 1 <;> rfl
  have ht : HasDerivAt (fun x : ℝ => 2 - x) (-1) p := by
    convert (hasDerivAt_id p).const_sub (2 : ℝ) using 1 <;> rfl
  have hl := ((hasDerivAt_id p).const_mul ((n : ℝ) + 1)).sub_const (2 : ℝ)
  have h := hl.add (ht.mul (hb.pow n))
  convert h using 1
  all_goals first
    | rfl
    | (dsimp only [finiteStationaryDeriv, Pi.pow_apply]; ring)

private theorem finiteStationaryDeriv_hasDerivAt (n : ℕ) (p : ℝ) :
    HasDerivAt (finiteStationaryDeriv n)
      (2 * (n : ℝ) * (1 - p) ^ (n - 1) + (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        (2 - p) * (1 - p) ^ (n - 2)) p := by
  have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    convert (hasDerivAt_id p).const_sub (1 : ℝ) using 1 <;> rfl
  have ht : HasDerivAt (fun x : ℝ => 2 - x) (-1) p := by
    convert (hasDerivAt_id p).const_sub (2 : ℝ) using 1 <;> rfl
  have h := ((hasDerivAt_const p ((n : ℝ) + 1)).sub (hb.pow n)).sub
    ((ht.mul (hb.pow (n - 1))).const_mul (n : ℝ))
  have he : n - 1 - 1 = n - 2 := by omega
  convert h using 1
  all_goals first
    | rfl
    | (funext x; dsimp only [finiteStationaryDeriv, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
    | (simp only [Pi.pow_apply, he]; ring)

private theorem finiteStationary_strictConvex (n : ℕ) (hn : 2 ≤ n) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (finiteStationary n) := by
  have hd : deriv (finiteStationary n) = finiteStationaryDeriv n := by
    funext p
    exact (finiteStationary_hasDerivAt n p).deriv
  have hdd (p : ℝ) : (deriv^[2] (finiteStationary n)) p =
      2 * (n : ℝ) * (1 - p) ^ (n - 1) + (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        (2 - p) * (1 - p) ^ (n - 2) := by
    change deriv (deriv (finiteStationary n)) p = _
    rw [hd]
    exact (finiteStationaryDeriv_hasDerivAt n p).deriv
  have hc : Continuous (finiteStationary n) := by unfold finiteStationary; fun_prop
  apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hc.continuousOn
  intro p hp
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hp
  rw [hdd p]
  have hN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 - p := sub_pos.mpr hp'.2
  have ht : 0 ≤ 2 - p := by linarith [hp'.2]
  have hm : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

private theorem finiteStationary_signs (n : ℕ) (hn : 2 ≤ n) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hrG : finiteStationary n r = 0) :
    (∀ p : ℝ, 0 < p → p < r → finiteStationary n p < 0) ∧
      (∀ p : ℝ, r < p → p ≤ 1 → 0 < finiteStationary n p) := by
  have hc := finiteStationary_strictConvex n hn
  have hzero : finiteStationary n 0 = 0 := by simp [finiteStationary]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  constructor
  · intro p hp0 hpr
    have ha : 0 < 1 - p / r := sub_pos.mpr ((div_lt_one hr0).mpr hpr)
    have hb : 0 < p / r := div_pos hp0 hr0
    have hab : (1 - p / r) + p / r = 1 := by ring
    have h := hc.2 h0 hr (ne_of_lt hr0) ha hb hab
    have hcancel : (p / r) * r = p := div_mul_cancel₀ p (ne_of_gt hr0)
    simpa only [smul_eq_mul, mul_zero, zero_add, hcancel, hzero, hrG] using h
  · intro p hrp hp1
    have hp0 : 0 < p := hr0.trans hrp
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
    have ha : 0 < 1 - r / p := sub_pos.mpr ((div_lt_one hp0).mpr hrp)
    have hb : 0 < r / p := div_pos hr0 hp0
    have hab : (1 - r / p) + r / p = 1 := by ring
    have h := hc.2 h0 hp (ne_of_lt hp0) ha hb hab
    have hcancel : (r / p) * p = r := div_mul_cancel₀ r (ne_of_gt hp0)
    have hprod : 0 < (r / p) * finiteStationary n p := by
      simpa only [smul_eq_mul, mul_zero, zero_add, hcancel, hzero, hrG] using h
    exact pos_of_mul_pos_right hprod (div_nonneg hr0.le hp0.le)

private theorem finiteFormula_strict_min (n : ℕ) (hn : 2 ≤ n) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hrG : finiteStationary n r = 0) :
    ∀ p : ℝ, 0 < p → p < 1 → p ≠ r →
      leadingOnesUniformExpectedRuntimeFormula n r < leadingOnesUniformExpectedRuntimeFormula n p := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hneg, hpos⟩ := finiteStationary_signs n hn r hr0 hr1 hrG
  have hc (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      ContinuousAt (leadingOnesUniformExpectedRuntimeFormula n) x :=
    (leadingOnes_fixedRate_finite_hasDerivAt n hn1 x hx0 hx1).continuousAt
  intro p hp0 hp1 hpne
  rcases lt_trichotomy p r with hpr | heq | hrp
  · have ha : StrictAntiOn (leadingOnesUniformExpectedRuntimeFormula n) (Set.Icc p r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc p r)
      · intro x hx
        exact (hc x (lt_of_lt_of_le hp0 hx.1) (lt_of_le_of_lt hx.2 hr1)).continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo p r := by simpa only [interior_Icc] using hx
        have hx0 : 0 < x := hp0.trans hx'.1
        have hx1 : x < 1 := hx'.2.trans hr1
        rw [(leadingOnes_fixedRate_finite_hasDerivAt n hn1 x hx0 hx1).deriv]
        change finiteStationary n x / (2 * x ^ 3 * (1 - x) ^ n) < 0
        have hq : 0 < 1 - x := sub_pos.mpr hx1
        exact div_neg_of_neg_of_pos (hneg x hx0 hx'.2) (by positivity)
    exact ha ⟨le_rfl, hpr.le⟩ ⟨hpr.le, le_rfl⟩ hpr
  · exact (hpne heq).elim
  · have hm : StrictMonoOn (leadingOnesUniformExpectedRuntimeFormula n) (Set.Icc r p) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc r p)
      · intro x hx
        exact (hc x (lt_of_lt_of_le hr0 hx.1) (lt_of_le_of_lt hx.2 hp1)).continuousWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo r p := by simpa only [interior_Icc] using hx
        have hx0 : 0 < x := hr0.trans hx'.1
        have hx1 : x < 1 := hx'.2.trans hp1
        rw [(leadingOnes_fixedRate_finite_hasDerivAt n hn1 x hx0 hx1).deriv]
        change 0 < finiteStationary n x / (2 * x ^ 3 * (1 - x) ^ n)
        have hq : 0 < 1 - x := sub_pos.mpr hx1
        exact div_pos (hpos x hx'.1 hx1.le) (by positivity)
    exact hm ⟨le_rfl, hrp.le⟩ ⟨hrp.le, le_rfl⟩ hrp

private theorem finiteFormula_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ leadingOnesUniformExpectedRuntimeFormula n p := by
  rw [leadingOnesUniformExpectedRuntimeFormula_eq n p]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro j _
  exact inv_nonneg.mpr (mul_nonneg hp0.le (pow_nonneg (sub_pos.mpr hp1).le _))

/-- In every dimension at least two, a unique interior fixed mutation rate
strictly minimizes the actual uniform-start LeadingOnes runtime.
Convergence of these finite-dimensional rates is established separately below. -/
theorem leadingOnes_fixedRate_finite_unique_minimum (n : ℕ) (hn : 2 ≤ n) :
    let M : ℝ → ENNReal := fun p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n)))
        (leadingOnesTarget n) x
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 < (n : ℝ) * r ∧ (n : ℝ) * r < 2 ∧
      ∀ p : ℝ, 0 < p → p < 1 → p ≠ r → M r < M p := by
  letI : MeasurableSpace (BitString n) := ⊤
  letI : MeasurableSingletonClass (BitString n) := ⟨fun _ => by simp⟩
  let M : ℝ → ENNReal := fun p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
    ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n)))
      (leadingOnesTarget n) x
  change ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 < (n : ℝ) * r ∧ (n : ℝ) * r < 2 ∧
    ∀ p : ℝ, 0 < p → p < 1 → p ≠ r → M r < M p
  have hmean (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
      M p = ENNReal.ofReal (leadingOnesUniformExpectedRuntimeFormula n p) := by
    have h := leadingOnesUniformFirstHittingTimeExpectation_eq_formula (n := n) hp0 hp1
    rw [leadingOnesUniformFirstHittingTimeExpectation_eq_runtimeSup_average] at h
    exact h
  obtain ⟨r, hr0, hr1, hrlo, hrhi, hrG, _⟩ := leadingOnes_fixedRate_finite_stationary_exists n hn
  refine ⟨r, hr0, hr1, hrlo, hrhi, ?_⟩
  intro p hp0 hp1 hpne
  rw [hmean r hr0 hr1, hmean p hp0 hp1]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteFormula_nonneg n r hr0 hr1)).mpr
  exact finiteFormula_strict_min n hn r hr0 hr1 hrG p hp0 hp1 hpne

open Filter

private noncomputable def finiteOptimalRate (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then Classical.choose (leadingOnes_fixedRate_finite_stationary_exists n hn) else 0

private theorem finiteOptimalRate_spec (n : ℕ) (hn : 2 ≤ n) :
    0 < finiteOptimalRate n ∧ finiteOptimalRate n < 1 ∧
      1 < (n : ℝ) * finiteOptimalRate n ∧ (n : ℝ) * finiteOptimalRate n < 2 ∧
      finiteStationary n (finiteOptimalRate n) = 0 := by
  unfold finiteOptimalRate
  rw [dif_pos hn]
  have h := Classical.choose_spec (leadingOnes_fixedRate_finite_stationary_exists n hn)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem finiteStationary_scaled_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => finiteStationary n (c / (n : ℝ)))
      atTop (nhds (c - 2 + 2 * Real.exp (-c))) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (nhds 0)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hc : Tendsto (fun _n : ℕ => c) atTop (nhds c) := tendsto_const_nhds
  have hs : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hc.mul hinv
  have hp : Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ n)
      atTop (nhds (Real.exp (-c))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-c)
  have hlim : Tendsto (fun n : ℕ => c + c / (n : ℝ) - 2 +
      (2 - c / (n : ℝ)) * (1 - c / (n : ℝ)) ^ n)
      atTop (nhds (c - 2 + 2 * Real.exp (-c))) := by
    have h := ((hc.add hs).sub (tendsto_const_nhds (x := (2 : ℝ)))).add
      (((tendsto_const_nhds (x := (2 : ℝ))).sub hs).mul hp)
    simpa only [add_zero, sub_zero] using h
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlinear : ((n : ℝ) + 1) * (c / (n : ℝ)) = c + c / (n : ℝ) := by
    field_simp [hN]
  dsimp only [finiteStationary]
  rw [hlinear]

private theorem limitingStationary_signs (c : ℝ) (hc1 : 1 < c)
    (hroot : (2 - c) * Real.exp c = 2) :
    (∀ a : ℝ, 1 < a → a < c → a - 2 + 2 * Real.exp (-a) < 0) ∧
      (∀ b : ℝ, c < b → 0 < b - 2 + 2 * Real.exp (-b)) := by
  have hanti := proposed_leadingOnes_stationaryFactor_strictAntiOn
  have hfactor (x : ℝ) : x - 2 + 2 * Real.exp (-x) =
      Real.exp (-x) * (2 - (2 - x) * Real.exp x) := by
    simp only [Real.exp_neg]
    field_simp [Real.exp_ne_zero x]
    ring
  constructor
  · intro a ha hac
    have hA : 2 < (2 - a) * Real.exp a := by
      have h := hanti (show a ∈ Set.Ioi 1 from ha) (show c ∈ Set.Ioi 1 from hc1) hac
      simpa only [hroot] using h
    rw [hfactor a]
    exact mul_neg_of_pos_of_neg (Real.exp_pos (-a)) (sub_neg.mpr hA)
  · intro b hcb
    have hb1 : 1 < b := hc1.trans hcb
    have hA : (2 - b) * Real.exp b < 2 := by
      have h := hanti (show c ∈ Set.Ioi 1 from hc1) (show b ∈ Set.Ioi 1 from hb1) hcb
      simpa only [hroot] using h
    rw [hfactor b]
    exact mul_pos (Real.exp_pos (-b)) (sub_pos.mpr hA)

private theorem finiteStationary_root_order (n : ℕ) (hn : 2 ≤ n) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hrG : finiteStationary n r = 0)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (finiteStationary n p < 0 ↔ p < r) ∧ (0 < finiteStationary n p ↔ r < p) := by
  obtain ⟨hneg, hpos⟩ := finiteStationary_signs n hn r hr0 hr1 hrG
  constructor
  · constructor
    · intro hg
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
      · have hh := hpos p hlt hp1.le
        linarith
      · have hz : finiteStationary n p = 0 := by rw [← heq]; exact hrG
        linarith
    · exact hneg p hp0
  · constructor
    · intro hg
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
      · have hh := hneg p hp0 hlt
        linarith
      · have hz : finiteStationary n p = 0 := by rw [heq]; exact hrG
        linarith
    · intro hrp
      exact hpos p hrp hp1.le

private theorem finiteOptimalRate_scaled_tendsto (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2)
    (hroot : (2 - c) * Real.exp c = 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * finiteOptimalRate n) atTop (nhds c) := by
  obtain ⟨hneg, hpos⟩ := limitingStationary_signs c hc1 hroot
  apply tendsto_order.2
  constructor
  · intro a ha
    have hmax : max (1 : ℝ) a < c := max_lt_iff.mpr ⟨hc1, ha⟩
    obtain ⟨u, humax, huc⟩ := exists_between hmax
    have hu1 : 1 < u := lt_of_le_of_lt (le_max_left 1 a) humax
    have hau : a < u := lt_of_le_of_lt (le_max_right 1 a) humax
    have hu2 : u < 2 := huc.trans hc2
    have hevent : ∀ᶠ n : ℕ in atTop, finiteStationary n (u / (n : ℝ)) < 0 :=
      (finiteStationary_scaled_tendsto u).eventually_lt
        (tendsto_const_nhds : Tendsto (fun _n : ℕ => (0 : ℝ)) atTop (nhds 0)) (hneg u hu1 huc)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hevent] with n hn hGn
    obtain ⟨hr0, hr1, _hlo, _hhi, hrG⟩ := finiteOptimalRate_spec n hn
    have hN2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < (n : ℝ) := by linarith
    have huN : u < (n : ℝ) := lt_of_lt_of_le hu2 hN2
    have hup0 : 0 < u / (n : ℝ) := div_pos (lt_trans (by norm_num : (0 : ℝ) < 1) hu1) hN0
    have hup1 : u / (n : ℝ) < 1 := (div_lt_one hN0).mpr huN
    have hcomp : u / (n : ℝ) < finiteOptimalRate n :=
      (finiteStationary_root_order n hn (finiteOptimalRate n) hr0 hr1 hrG (u / (n : ℝ)) hup0 hup1).1.mp hGn
    have hscaled := (div_lt_iff₀ hN0).mp hcomp
    rw [mul_comm] at hscaled
    exact hau.trans hscaled
  · intro b hb
    have hmin : c < min (2 : ℝ) b := lt_min hc2 hb
    obtain ⟨v, hcv, hvmin⟩ := exists_between hmin
    have hv2 : v < 2 := lt_of_lt_of_le hvmin (min_le_left 2 b)
    have hvb : v < b := lt_of_lt_of_le hvmin (min_le_right 2 b)
    have hv1 : 1 < v := hc1.trans hcv
    have hevent : ∀ᶠ n : ℕ in atTop, 0 < finiteStationary n (v / (n : ℝ)) :=
      (tendsto_const_nhds : Tendsto (fun _n : ℕ => (0 : ℝ)) atTop (nhds 0)).eventually_lt
        (finiteStationary_scaled_tendsto v) (hpos v hcv)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hevent] with n hn hGn
    obtain ⟨hr0, hr1, _hlo, _hhi, hrG⟩ := finiteOptimalRate_spec n hn
    have hN2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hvN : v < (n : ℝ) := lt_of_lt_of_le hv2 hN2
    have hvp0 : 0 < v / (n : ℝ) := div_pos (lt_trans (by norm_num : (0 : ℝ) < 1) hv1) hN0
    have hvp1 : v / (n : ℝ) < 1 := (div_lt_one hN0).mpr hvN
    have hcomp : finiteOptimalRate n < v / (n : ℝ) :=
      (finiteStationary_root_order n hn (finiteOptimalRate n) hr0 hr1 hrG (v / (n : ℝ)) hvp0 hvp1).2.mp hGn
    have hscaled := (lt_div_iff₀ hN0).mp hcomp
    rw [mul_comm] at hscaled
    exact hscaled.trans hvb

/-- Actual finite-dimensional optimal fixed rates converge, after scaling,
to the unique positive limiting stationary constant. Optimization concerns
dimensions at least two; the first two sequence values do not affect the limit. -/
theorem leadingOnes_fixedRate_finite_optima_scaled_tendsto :
    let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (2 - c) * Real.exp c = 2 ∧
      ∃ rates : ℕ → ℝ,
        (∀ n : ℕ, 2 ≤ n → 0 < rates n ∧ rates n < 1 ∧
          1 < (n : ℝ) * rates n ∧ (n : ℝ) * rates n < 2 ∧
          ∀ p : ℝ, 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
        Tendsto (fun n : ℕ => (n : ℝ) * rates n) atTop (nhds c) := by
  let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
    ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
  change ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (2 - c) * Real.exp c = 2 ∧
    ∃ rates : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n → 0 < rates n ∧ rates n < 1 ∧
        1 < (n : ℝ) * rates n ∧ (n : ℝ) * rates n < 2 ∧
        ∀ p : ℝ, 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * rates n) atTop (nhds c)
  have hmean (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
      M n p = ENNReal.ofReal (leadingOnesUniformExpectedRuntimeFormula n p) := by
    letI : MeasurableSpace (BitString n) := ⊤
    letI : MeasurableSingletonClass (BitString n) := ⟨fun _ => by simp⟩
    have h := leadingOnesUniformFirstHittingTimeExpectation_eq_formula (n := n) hp0 hp1
    rw [leadingOnesUniformFirstHittingTimeExpectation_eq_runtimeSup_average] at h
    exact h
  obtain ⟨c, hc1, hc2, hroot, _hmin, _hunique⟩ := leadingOnes_fixedRate_unique_optimum
  refine ⟨c, hc1, hc2, hroot, finiteOptimalRate, ?_, finiteOptimalRate_scaled_tendsto c hc1 hc2 hroot⟩
  intro n hn
  obtain ⟨hr0, hr1, hlo, hhi, hrG⟩ := finiteOptimalRate_spec n hn
  refine ⟨hr0, hr1, hlo, hhi, ?_⟩
  intro p hp0 hp1 hpne
  rw [hmean n (finiteOptimalRate n) hr0 hr1, hmean n p hp0 hp1]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteFormula_nonneg n (finiteOptimalRate n) hr0 hr1)).mpr
  exact finiteFormula_strict_min n hn (finiteOptimalRate n) hr0 hr1 hrG p hp0 hp1 hpne

private theorem sourcePrecision_lower_sign :
    (2 : ℝ) < (2 - 199203 / 125000) * Real.exp (199203 / 125000) := by
  let x : ℝ := 199203 / 250000
  let S : ℝ := ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ)
  have hS : S ≤ Real.exp x := Real.sum_le_exp_of_nonneg (by norm_num [x]) 12
  have hS0 : 0 ≤ S := by positivity
  have hnum : (2 : ℝ) < (2 - 199203 / 125000) * S ^ 2 := by
    norm_num [S, x, Finset.sum_range_succ, Nat.factorial]
  calc
    (2 : ℝ) < (2 - 199203 / 125000) * S ^ 2 := hnum
    _ ≤ (2 - 199203 / 125000) * Real.exp x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; norm_num [x]

private theorem sourcePrecision_upper_sign :
    (2 - 12749 / 8000) * Real.exp (12749 / 8000) < (2 : ℝ) := by
  let x : ℝ := 12749 / 16000
  let S : ℝ := ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ)
  let B : ℝ := S + x ^ 12 * (12 + 1) / ((Nat.factorial 12 : ℝ) * 12)
  have hB : Real.exp x ≤ B :=
    Real.exp_bound' (by norm_num [x]) (by norm_num [x]) (n := 12) (by norm_num)
  have hnum : (2 - 12749 / 8000) * B ^ 2 < (2 : ℝ) := by
    norm_num [B, S, x, Finset.sum_range_succ, Nat.factorial]
  calc
    _ = (2 - 12749 / 8000) * Real.exp x ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 2; norm_num [x]
    _ ≤ (2 - 12749 / 8000) * B ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos x).le hB 2) (by norm_num)
    _ < (2 : ℝ) := hnum

private theorem sourcePrecision_bounds (c : ℝ) (hc1 : 1 < c)
    (hroot : (2 - c) * Real.exp c = 2) :
    (199203 / 125000 : ℝ) < c ∧ c < (12749 / 8000 : ℝ) ∧
      (154413 / 200000 : ℝ) < leadingOnesFixedRateCoefficient c ∧
        leadingOnesFixedRateCoefficient c < (30883 / 40000 : ℝ) := by
  have hanti := proposed_leadingOnes_stationaryFactor_strictAntiOn.antitoneOn
  have hlo : (199203 / 125000 : ℝ) < c := by
    by_contra hnot
    have hh := hanti (show c ∈ Set.Ioi (1 : ℝ) from hc1)
      (by norm_num : (199203 / 125000 : ℝ) ∈ Set.Ioi 1) (le_of_not_gt hnot)
    dsimp only at hh
    rw [hroot] at hh
    linarith only [hh, sourcePrecision_lower_sign]
  have hhi : c < (12749 / 8000 : ℝ) := by
    by_contra hnot
    have hh := hanti (by norm_num : (12749 / 8000 : ℝ) ∈ Set.Ioi 1)
      (show c ∈ Set.Ioi (1 : ℝ) from hc1) (le_of_not_gt hnot)
    dsimp only at hh
    rw [hroot] at hh
    linarith only [hh, sourcePrecision_upper_sign]
  have hc0 : 0 < c := by linarith
  have hc2 : c < 2 := by linarith only [hhi]
  have htwo : 2 - c ≠ 0 := (sub_pos.mpr hc2).ne'
  have hexp : Real.exp c = 2 / (2 - c) := by
    apply (eq_div_iff htwo).2
    nlinarith only [hroot]
  have hformula : leadingOnesFixedRateCoefficient c = 1 / (2 * c * (2 - c)) := by
    unfold leadingOnesFixedRateCoefficient
    rw [hexp]
    field_simp [hc0.ne', htwo]
    ring
  have hden : 0 < 2 * c * (2 - c) := by positivity
  have hdenUpper : 2 * c * (2 - c) < 2 * (199203 / 125000 : ℝ) * (2 - 199203 / 125000) := by
    have hh := mul_pos (sub_pos.mpr hlo) (show 0 < c + 199203 / 125000 - 2 by linarith)
    nlinarith only [hh]
  have hdenLower : 2 * (12749 / 8000 : ℝ) * (2 - 12749 / 8000) < 2 * c * (2 - c) := by
    have hh := mul_pos (sub_pos.mpr hhi) (show 0 < 12749 / 8000 + c - 2 by linarith)
    nlinarith only [hh]
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hformula]
    apply (lt_div_iff₀ hden).2
    nlinarith only [hdenUpper]
  · rw [hformula]
    apply (div_lt_iff₀ hden).2
    nlinarith only [hdenLower]

/-- Exact nearest-decimal certificates at the genuine fixed-scale minimizer.
The source's four-decimal rate is confirmed; its printed coefficient0.77201
is distinct from the certified nearest-five-decimal value0.77207. -/
theorem leadingOnes_fixedRate_source_precision :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (2 - c) * Real.exp c = 2 ∧
      (∀ d : ℝ, 0 < d → leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) ∧
      round (10000 * c) = (15936 : ℤ) ∧
        round (100000 * leadingOnesFixedRateCoefficient c) = (77207 : ℤ) := by
  obtain ⟨c, hc1, hc2, hroot, hmin, _hunique⟩ := leadingOnes_fixedRate_unique_optimum
  obtain ⟨hlo, hhi, hFlo, hFhi⟩ := sourcePrecision_bounds c hc1 hroot
  refine ⟨c, hc1, hc2, hroot, hmin, ?_, ?_⟩
  · rw [round_eq]
    apply Int.floor_eq_iff.mpr
    constructor <;> nlinarith only [hlo, hhi]
  · rw [round_eq]
    apply Int.floor_eq_iff.mpr
    constructor <;> nlinarith only [hFlo, hFhi]

private theorem finiteMean_normalized_lower (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * leadingOnesFixedRateCoefficient ((n : ℝ) * p) ≤
      leadingOnesUniformExpectedRuntimeFormula n p / (n : ℝ) ^ 2 := by
  let N : ℝ := n
  let q : ℝ := 1 - p
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hq : 0 < q := sub_pos.mpr hp1
  have hqexp : q ≤ Real.exp (-p) := by
    have hh := Real.add_one_le_exp (-p)
    dsimp only [q]
    linarith only [hh]
  have hmul : q * Real.exp p ≤ 1 := by
    calc
      _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_right hqexp (Real.exp_pos p).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hExp : Real.exp p ≤ 1 / q := (le_div_iff₀ hq).2 (by nlinarith only [hmul])
  have hPow : Real.exp (N * p) ≤ (q⁻¹) ^ n := by
    calc
      _ = Real.exp p ^ n := by dsimp only [N]; rw [Real.exp_nat_mul]
      _ ≤ (1 / q) ^ n := pow_le_pow_left₀ (Real.exp_pos p).le hExp n
      _ = _ := by rw [one_div]
  have hgeom : leadingOnesUniformExpectedRuntimeFormula n p / N ^ 2 =
      q * (((q⁻¹) ^ n - 1) / (2 * (N * p) ^ 2)) := by
    rw [leadingOnes_uniform_formula_geometric n p hp0.ne' hq.ne']
    dsimp only [q]
    field_simp [hN.ne', hp0.ne', hq.ne']
  change q * ((Real.exp (N * p) - 1) / (2 * (N * p) ^ 2)) ≤ _
  rw [hgeom]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_right hPow 1) (by positivity)) hq.le

private theorem finiteOptimalRate_cost_tendsto (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2)
    (hroot : (2 - c) * Real.exp c = 2)
    (hmin : ∀ d : ℝ, 0 < d → leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) :
    Tendsto (fun n : ℕ => leadingOnesUniformExpectedRuntimeFormula n (finiteOptimalRate n) / (n : ℝ) ^ 2)
      atTop (nhds (leadingOnesFixedRateCoefficient c)) := by
  have hc0 : 0 < c := by linarith
  have hScaled := finiteOptimalRate_scaled_tendsto c hc1 hc2 hroot
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hZero : Tendsto finiteOptimalRate atTop (nhds (0 : ℝ)) := by
    have hh : Tendsto (fun n : ℕ => ((n : ℝ) * finiteOptimalRate n) * (n : ℝ)⁻¹)
        atTop (nhds (0 : ℝ)) := by simpa only [mul_zero] using hScaled.mul hInv
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hN]
  have hLower : Tendsto (fun n : ℕ => (1 - finiteOptimalRate n) * leadingOnesFixedRateCoefficient c)
      atTop (nhds (leadingOnesFixedRateCoefficient c)) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hZero).mul_const (leadingOnesFixedRateCoefficient c)
  have hUpper : Tendsto (fun n : ℕ => leadingOnesUniformExpectedRuntimeFormula n (c / (n : ℝ)) / (n : ℝ) ^ 2)
      atTop (nhds (leadingOnesFixedRateCoefficient c)) := by
    apply (leadingOnes_scaled_fixedRate_limit c hc0).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [scaledMutationRate_eq_div_of_pos (by omega : 0 < n)]
  have hLarge : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨hr0, hr1, _hlo, _hhi, _hrG⟩ := finiteOptimalRate_spec n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (mul_le_mul_of_nonneg_left (hmin ((n : ℝ) * finiteOptimalRate n) (mul_pos hN hr0))
      (sub_pos.mpr hr1).le).trans (finiteMean_normalized_lower n (by omega) (finiteOptimalRate n) hr0 hr1)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hLarge] with n hn hcn
    obtain ⟨hr0, hr1, _hlo, _hhi, hrG⟩ := finiteOptimalRate_spec n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp0 : 0 < c / (n : ℝ) := div_pos hc0 hN
    have hp1 : c / (n : ℝ) < 1 := (div_lt_one hN).mpr hcn
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases heq : c / (n : ℝ) = finiteOptimalRate n
    · rw [heq]
    · exact (finiteFormula_strict_min n hn (finiteOptimalRate n) hr0 hr1 hrG _ hp0 hp1 heq).le

/-- The same actual finite optimal rates have both the source rate limit and
the normalized optimal-cost limit. Finiteness is explicit before the actual
extended mean is converted to a real number. -/
theorem leadingOnes_fixedRate_finite_optimalCost_tendsto :
    let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (2 - c) * Real.exp c = 2 ∧
      ∃ rates : ℕ → ℝ,
        (∀ n : ℕ, 2 ≤ n → 0 < rates n ∧ rates n < 1 ∧ M n (rates n) ≠ ⊤ ∧
          ∀ p : ℝ, 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
        Tendsto (fun n : ℕ => (n : ℝ) * rates n) atTop (nhds c) ∧
          Tendsto (fun n : ℕ => (M n (rates n)).toReal / (n : ℝ) ^ 2)
            atTop (nhds (leadingOnesFixedRateCoefficient c)) := by
  let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
    ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
  change ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (2 - c) * Real.exp c = 2 ∧
    ∃ rates : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n → 0 < rates n ∧ rates n < 1 ∧ M n (rates n) ≠ ⊤ ∧
        ∀ p : ℝ, 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * rates n) atTop (nhds c) ∧
        Tendsto (fun n : ℕ => (M n (rates n)).toReal / (n : ℝ) ^ 2)
          atTop (nhds (leadingOnesFixedRateCoefficient c))
  have hmean (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
      M n p = ENNReal.ofReal (leadingOnesUniformExpectedRuntimeFormula n p) := by
    letI : MeasurableSpace (BitString n) := ⊤
    letI : MeasurableSingletonClass (BitString n) := ⟨fun _ => by simp⟩
    have h := leadingOnesUniformFirstHittingTimeExpectation_eq_formula (n := n) hp0 hp1
    rw [leadingOnesUniformFirstHittingTimeExpectation_eq_runtimeSup_average] at h
    exact h
  obtain ⟨c, hc1, hc2, hroot, hmin, _hunique⟩ := leadingOnes_fixedRate_unique_optimum
  refine ⟨c, hc1, hc2, hroot, finiteOptimalRate, ?_, finiteOptimalRate_scaled_tendsto c hc1 hc2 hroot, ?_⟩
  · intro n hn
    obtain ⟨hr0, hr1, _hlo, _hhi, hrG⟩ := finiteOptimalRate_spec n hn
    refine ⟨hr0, hr1, ?_, ?_⟩
    · rw [hmean n (finiteOptimalRate n) hr0 hr1]
      exact ENNReal.ofReal_ne_top
    · intro p hp0 hp1 hpne
      rw [hmean n (finiteOptimalRate n) hr0 hr1, hmean n p hp0 hp1]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (finiteFormula_nonneg n (finiteOptimalRate n) hr0 hr1)).mpr
        (finiteFormula_strict_min n hn (finiteOptimalRate n) hr0 hr1 hrG p hp0 hp1 hpne)
  · apply (finiteOptimalRate_cost_tendsto c hc1 hc2 hroot hmin).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨hr0, hr1, _hlo, _hhi, _hrG⟩ := finiteOptimalRate_spec n hn
    rw [hmean n (finiteOptimalRate n) hr0 hr1, ENNReal.toReal_ofReal (finiteFormula_nonneg n (finiteOptimalRate n) hr0 hr1)]

end ECRuntime
