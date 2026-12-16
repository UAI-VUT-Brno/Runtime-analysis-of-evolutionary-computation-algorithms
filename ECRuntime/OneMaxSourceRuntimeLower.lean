import ECRuntime.OneMaxSourceInitialization
import ECRuntime.GenericFixedTargetAdditiveDriftLower

open scoped BigOperators
namespace ECRuntime

private def sourceComplement (n : ℕ) : BitString n ≃ BitString n :=
  Equiv.piCongrRight (fun _ : Fin n => Equiv.boolNot)

private theorem sourceComplement_count {n : ℕ} (x : BitString n) :
    oneCount (sourceComplement n x) = zeroCount x := by rfl

private theorem sourceComplement_mutate {n : ℕ} (x : BitString n) (M : MutationMask n) :
    sourceComplement n (mutateWithMask x M) = mutateWithMask (sourceComplement n x) M := by
  funext i
  by_cases hi : i ∈ M <;> cases hx : x i <;>
    simp [sourceComplement, mutateWithMask, flipBit, hi, hx]

private theorem sourceComplement_select {n : ℕ} (x y : BitString n) :
    sourceComplement n (elitistSelect oneMaxReal x y) =
      elitistSelect (fun z : BitString n => -(oneCount z : ℝ))
        (sourceComplement n x) (sourceComplement n y) := by
  have hx : (oneCount x : ℝ) + (zeroCount x : ℝ) = (n : ℝ) := by
    exact_mod_cast oneCount_add_zeroCount x
  have hy : (oneCount y : ℝ) + (zeroCount y : ℝ) = (n : ℝ) := by
    exact_mod_cast oneCount_add_zeroCount y
  have hiff : oneMaxReal x ≤ oneMaxReal y ↔
      -(oneCount (sourceComplement n x) : ℝ) ≤ -(oneCount (sourceComplement n y) : ℝ) := by
    simp only [oneMaxReal, oneMax, sourceComplement_count]
    constructor <;> intro h <;> linarith
  unfold elitistSelect
  by_cases h : oneMaxReal x ≤ oneMaxReal y
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]

private theorem sourceComplement_selectedAfterMask {n : ℕ} (x : BitString n) (M : MutationMask n) :
    sourceComplement n (selectedAfterMask oneMaxReal x M) =
      selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) (sourceComplement n x) M := by
  unfold selectedAfterMask
  rw [← sourceComplement_mutate]
  exact sourceComplement_select x (mutateWithMask x M)

private theorem sourceComplement_expected_countTest {n : ℕ} (p : ℝ) (F : ℕ → ℝ) (x : BitString n) :
    (∑ y : BitString n, onePlusOneTransition p oneMaxReal x y * (F (zeroCount x) - F (zeroCount y))) =
      ∑ y : BitString n, onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ))
        (sourceComplement n x) y * (F (oneCount (sourceComplement n x)) - F (oneCount y)) := by
  classical
  change (∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
    (selectedAfterMask oneMaxReal x) y * (F (zeroCount x) - F (zeroCount y))) =
    ∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
      (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) (sourceComplement n x)) y *
        (F (oneCount (sourceComplement n x)) - F (oneCount y))
  rw [pushforwardWeight_expectation, pushforwardWeight_expectation]
  apply Finset.sum_congr rfl
  intro M _
  have hselected : oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ))
      (sourceComplement n x) M) = zeroCount (selectedAfterMask oneMaxReal x M) := by
    rw [← sourceComplement_selectedAfterMask, sourceComplement_count]
  rw [sourceComplement_count, hselected]

private theorem sourceComplement_sum_countTest {n : ℕ} (F : ℕ → ℝ) :
    (∑ x : BitString n, F (zeroCount x)) = ∑ x : BitString n, F (oneCount x) := by
  refine Fintype.sum_equiv (sourceComplement n) _ _ ?_
  intro x
  rw [sourceComplement_count]

/-- The finite source T6 harmonic lower bound for the actual maximizing
OneMax algorithm with uniform initialization. The mean counts mutation
iterations; adding the initial fitness query preserves this lower bound. -/
theorem oneMax_source_uniformFixedTarget_runtimeMean_lower
    {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hsrc : p ≤ 1 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)))
    (k : ℕ) (hk : k ≤ n)
    (hl : ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
      (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊ ≤ k) :
    let ell := ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
      (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊
    ENNReal.ofReal ((1 - 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ))) *
      (harmonicReal (n - ell) - harmonicReal (n - k)) / (p * (1 - p) ^ (n - 1))) ≤
      ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
        runtimeSup (onePlusOneTransition p oneMaxReal)
          ({y : BitString n | k ≤ oneCount y} : Set (BitString n)) x) := by
  classical
  let a := n - ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
    (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊
  let r := n - k
  let delta := 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ))
  let s := p * (1 - p) ^ (n - 1)
  let D := s * (1 + delta)
  let G := harmonicReal a - harmonicReal r
  let V : BitString n → ℝ := fun x =>
    harmonicReal (min (zeroCount x) a) - harmonicReal (min (zeroCount x) r)
  let C : ℝ := Fintype.card (BitString n)
  let bad : BitString n → ℝ := fun x => if zeroCount x < a then 1 else 0
  let epsilon := (∑ x : BitString n, bad x) / C
  let P : TransitionMatrix (BitString n) := onePlusOneTransition p oneMaxReal
  let target : Set (BitString n) := {y | k ≤ oneCount y}
  have hra : r ≤ a := Nat.sub_le_sub_left hl n
  have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  have hd0 : 0 < delta := by dsimp only [delta]; positivity
  have hs : 0 < s := mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)
  have hG : 0 ≤ G := sub_nonneg.mpr (harmonicReal_mono hra)
  change ENNReal.ofReal ((1 - delta) * G / s) ≤ _
  by_cases hdelta : delta < 1
  · have hq : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hLbig : (18 / 5 : ℝ) < Real.log (n : ℝ) := by
      have hh := (div_lt_one (show 0 < 5 * (1 - p) ^ 2 * Real.log (n : ℝ) by positivity)).1 hdelta
      have hb := mul_le_mul_of_nonneg_right hq hlog.le
      nlinarith only [hh, hb]
    have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hN.le
    have hden : 2 < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hsqrt hlog.le
      linarith
    have hpHalf : p ≤ 1 / 2 := hsrc.trans (one_div_le_one_div_of_le (by norm_num) hden.le)
    have hOneDelta : 0 < 1 + delta := by linarith
    have hD : 0 < D := mul_pos hs hOneDelta
    have hC : 0 < C := by
      dsimp only [C]
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BitString n))
    have hV (x : BitString n) : 0 ≤ V x :=
      sub_nonneg.mpr (harmonicReal_mono (min_le_min_left (zeroCount x) hra))
    have hzero (x : BitString n) (hx : x ∈ target) : V x = 0 := by
      have hpart := oneCount_add_zeroCount x
      have hz : zeroCount x ≤ r := by
        have hxc : k ≤ oneCount x := hx
        have he : n = r + k := (Nat.sub_add_cancel hk).symm
        apply Nat.le_of_add_le_add_right
        calc
          zeroCount x + k ≤ zeroCount x + oneCount x := Nat.add_le_add_left hxc _
          _ = n := by omega
          _ = r + k := he
      simp only [V, min_eq_left hz, min_eq_left (hz.trans hra), sub_self]
    have hstep (x : BitString n) : (∑ y : BitString n, P x y * (V x - V y)) ≤ D := by
      change (∑ y : BitString n, onePlusOneTransition p oneMaxReal x y *
        ((harmonicReal (min (zeroCount x) a) - harmonicReal (min (zeroCount x) r)) -
          (harmonicReal (min (zeroCount y) a) - harmonicReal (min (zeroCount y) r)))) ≤ D
      rw [sourceComplement_expected_countTest p (fun d => harmonicReal (min d a) - harmonicReal (min d r))]
      exact minOneMax_source_cappedHarmonicDrift_le hp0 hpHalf hlog hdelta r hra (sourceComplement n x)
    have hpoint (x : BitString n) : ENNReal.ofReal (V x / D) ≤ runtimeSup P target x := by
      by_cases hx : x ∈ target
      · rw [hzero x hx, zero_div, ENNReal.ofReal_zero]; exact bot_le
      · exact (proposed_genericFixedTarget_additiveDrift_runtimeLower P
          (onePlusOneTransition_stochastic hp0.le hp1.le oneMaxReal) target V hV hzero D hD
          (fun y _ => hstep y) x hx).trans_eq (runtimeSup_congr_target P target target (ds := fun y => Classical.propDecidable (y ∈ target)) rfl x)
    have hbad : epsilon ≤ delta ^ 2 := by
      have hh := uniformBitString_sourceResidual_badMass_le hp0 hp1 hlog hdelta
      change (∑ x : BitString n, if oneCount x < a then (1 : ℝ) else 0) / C ≤ delta ^ 2 at hh
      change (∑ x : BitString n, if zeroCount x < a then (1 : ℝ) else 0) / C ≤ delta ^ 2
      rw [sourceComplement_sum_countTest (fun d => if d < a then (1 : ℝ) else 0)]
      exact hh
    have hinitPoint (x : BitString n) : G * (1 - bad x) ≤ V x := by
      by_cases hx : zeroCount x < a
      · simpa only [bad, if_pos hx, sub_self, mul_zero] using hV x
      · have hax : a ≤ zeroCount x := by omega
        simp only [bad, if_neg hx, sub_zero, mul_one, V, G,
          min_eq_right hax, min_eq_right (hra.trans hax), le_refl]
    have hsumInit : G * (C - ∑ x : BitString n, bad x) ≤ ∑ x : BitString n, V x := by
      have hh := Finset.sum_le_sum (fun x (_hx : x ∈ (Finset.univ : Finset (BitString n))) => hinitPoint x)
      have hexpand : (∑ x : BitString n, G * (1 - bad x)) = G * (C - ∑ x : BitString n, bad x) := by
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [C]
        ring
      rwa [hexpand] at hh
    have hepsilon : epsilon * C = ∑ x : BitString n, bad x := div_mul_cancel₀ _ hC.ne'
    have havg : (1 - epsilon) * G ≤ (∑ x : BitString n, V x) / C := by
      apply (le_div_iff₀ hC).2
      calc
        _ = G * (C - epsilon * C) := by ring
        _ = G * (C - ∑ x : BitString n, bad x) := by rw [hepsilon]
        _ ≤ _ := hsumInit
    have havgDelta : (1 - delta ^ 2) * G ≤ (∑ x : BitString n, V x) / C :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hbad 1) hG).trans havg
    have hmeanScalar : (1 - delta) * G / s ≤ (∑ x : BitString n, V x / D) / C := by
      calc
        _ = ((1 - delta ^ 2) * G) / D := by
          dsimp only [D]
          field_simp [hs.ne', hOneDelta.ne']
          ring
        _ ≤ ((∑ x : BitString n, V x) / C) / D := div_le_div_of_nonneg_right havgDelta hD.le
        _ = _ := by rw [← Finset.sum_div]; ring
    have hcard : C = (2 : ℝ) ^ n := by
      simp only [C, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ ENNReal.ofReal ((∑ x : BitString n, V x / D) / C) := ENNReal.ofReal_le_ofReal hmeanScalar
      _ = ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, ENNReal.ofReal (V x / D)) := by
        rw [hcard, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
          ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hV x) hD.le)]
        simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
      _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum (fun x _ => hpoint x)) _
  · have hnonpos : (1 - delta) * G / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hG) hs.le
    rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
    exact bot_le


private theorem sourceT16_exp_error_le_inv_sq (N : ℝ) (hN : 4096 ≤ N) :
    Real.exp (-N / 18) ≤ 1 / N ^ 2 := by
  have hNp : 0 < N := by linarith only [hN]
  have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ N / 36 by positivity)
  have hprod : 0 ≤ N * (N - 2592) := mul_nonneg hNp.le (by linarith only [hN])
  have hhalf : N ≤ Real.exp (N / 36) := by nlinarith only [hquad, hprod, hN]
  have hfull : N ^ 2 ≤ Real.exp (N / 18) := by
    calc
      _ ≤ Real.exp (N / 36) ^ 2 := pow_le_pow_left₀ hNp.le hhalf 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ = 1 / Real.exp (N / 18) := by
      rw [show -N / 18 = -(N / 18) by ring, Real.exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos hNp 2) hfull

private theorem sourceT16_initial_badMass_le {n : ℕ} (hn : 4096 ≤ n) :
    (∑ x : BitString n, if (oneCount x : ℝ) < (n : ℝ) / 3 then (1 : ℝ) else 0) /
      (Fintype.card (BitString n) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
  classical
  let N : ℝ := n
  let a : ℕ := n / 3
  have hN : (4096 : ℝ) ≤ N := by change (4096 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hn0 : 0 < n := by omega
  have haN : a ≤ n := Nat.div_le_self n 3
  have hthird : (a : ℝ) ≤ N / 3 := by
    have hh : 3 * a ≤ n := by dsimp only [a]; omega
    have hhR : 3 * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh
    change (a : ℝ) ≤ (n : ℝ) / 3
    linarith only [hhR]
  have hcenter : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub haN]
    change N / 2 ≤ N - (a : ℝ)
    linarith only [hthird, hN]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hgauss :
      (∑ x : BitString n, if (oneCount x : ℝ) < N / 3 then (1 : ℝ) else 0) /
        (Fintype.card (BitString n) : ℝ) ≤ Real.exp (-N / 18) := by
    calc
      _ ≤ (∑ x : BitString n, if n - a ≤ zeroCount x then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
        rw [hcard]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : (oneCount x : ℝ) < N / 3
        · have hi : 3 * oneCount x < n := by
            have hh : 3 * (oneCount x : ℝ) < (n : ℝ) := by
              change (oneCount x : ℝ) < (n : ℝ) / 3 at hx
              linarith only [hx]
            exact_mod_cast hh
          have hz : n - a ≤ zeroCount x := by
            have hpart := oneCount_add_zeroCount x
            dsimp only [a]
            omega
          simp only [if_pos hx, if_pos hz, le_refl]
        · simp only [if_neg hx]
          split_ifs <;> norm_num
      _ = (∑ i ∈ Finset.Icc (n - a) n, (Nat.choose n i : ℝ)) / (2 : ℝ) ^ n := by
        rw [stage260_sum_by_zeroCount n (fun i => if n - a ≤ i then (1 : ℝ) else 0)]
        have hfilter : (Finset.range (n + 1)).filter (fun i => n - a ≤ i) = Finset.Icc (n - a) n := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter]
      _ ≤ Real.exp (-2 * (((n - a : ℕ) : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) :=
        binomial_upperTail_le_gaussian n (n - a) hn0 hcenter
      _ ≤ Real.exp (-N / 18) := by
        apply Real.exp_le_exp.mpr
        change -2 * (((n - a : ℕ) : ℝ) - N / 2) ^ 2 / N ≤ -N / 18
        apply (div_le_iff₀ hNp).2
        have hgap : N / 6 ≤ ((n - a : ℕ) : ℝ) - N / 2 := by
          rw [Nat.cast_sub haN]
          change N / 6 ≤ N - (a : ℝ) - N / 2
          linarith only [hthird]
        have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ N / 6) hgap 2
        nlinarith only [hs]
  have hlog1 : 1 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hNp).2
    exact Real.exp_one_lt_three.le.trans (by linarith only [hN])
  exact hgauss.trans ((sourceT16_exp_error_le_inv_sq N hN).trans
    (div_le_div_of_nonneg_right hlog1 (sq_nonneg N)))

/-- Principal source T16 with explicit uniform error constant1 and cutoff4096.
The actual uniform-start MAX runtime counts iterations, strengthening the
same numerical fitness-evaluation lower bound after the initial query. -/
theorem oneMax_source_T16_uniformRuntimeMean_lower {n : ℕ}
    (hn : 4096 ≤ n) (k : ℕ) (hkLower : 2 * (n : ℝ) / 3 < (k : ℝ)) (hkTop : k < n) :
    ENNReal.ofReal ((1 - Real.log (n : ℝ) / (n : ℝ) ^ 2) * Real.exp 1 * (n : ℝ) *
      (2 * Real.log ((Real.sqrt ((n : ℝ) / 3) + 2) /
        (Real.sqrt ((n - k : ℕ) : ℝ) + 2)) +
       Real.log (((n : ℝ) + 16 * ((n - k : ℕ) : ℝ) + 32 * Real.sqrt ((n - k : ℕ) : ℝ)) /
        ((n : ℝ) + 16 * ((n : ℝ) / 3) + 32 * Real.sqrt ((n : ℝ) / 3))))) ≤
      ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
        runtimeSup (onePlusOneTransition (1 / (n : ℝ)) oneMaxReal)
          ({y : BitString n | k ≤ oneCount y} : Set (BitString n)) x) := by
  classical
  let N : ℝ := n
  let r : ℕ := n - k
  let p : ℝ := 1 / N
  let D : ℝ := 1 / (Real.exp 1 * N)
  let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
    Real.log (N + 16 * t + 32 * Real.sqrt t)
  let Phi : ℕ → ℝ := fun d => F (max (r : ℝ) (min (N / 3) (d : ℝ))) - F (r : ℝ)
  let V : BitString n → ℝ := fun x => Phi (zeroCount x)
  let G : ℝ := 2 * Real.log ((Real.sqrt (N / 3) + 2) / (Real.sqrt (r : ℝ) + 2)) +
    Real.log ((N + 16 * (r : ℝ) + 32 * Real.sqrt (r : ℝ)) /
      (N + 16 * (N / 3) + 32 * Real.sqrt (N / 3)))
  let C : ℝ := Fintype.card (BitString n)
  let bad : BitString n → ℝ := fun x => if (zeroCount x : ℝ) < N / 3 then 1 else 0
  let epsilon : ℝ := (∑ x : BitString n, bad x) / C
  let P : TransitionMatrix (BitString n) := onePlusOneTransition p oneMaxReal
  let target : Set (BitString n) := {y | k ≤ oneCount y}
  change ENNReal.ofReal ((1 - Real.log N / N ^ 2) * Real.exp 1 * N * G) ≤
    ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n, runtimeSup P target x
  have hN : (4096 : ℝ) ≤ N := by change (4096 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p < 1 := by dsimp only [p]; exact (div_lt_one hNp).2 (by linarith only [hN])
  have hD : 0 < D := by dsimp only [D]; positivity
  have hrNat : 1 ≤ r := by dsimp only [r]; omega
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast hrNat
  have hrcap : (r : ℝ) ≤ N / 3 := by
    dsimp only [r]
    rw [Nat.cast_sub hkTop.le]
    change N - (k : ℝ) ≤ N / 3
    change 2 * N / 3 < (k : ℝ) at hkLower
    linarith only [hkLower]
  have hC : 0 < C := by
    dsimp only [C]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BitString n))
  have hbounds := sourceOneMax_clippedPotential_bounds N (r : ℝ)
    (show 256 ≤ N by linarith only [hN]) hr hrcap
  have hgap : F (N / 3) - F (r : ℝ) = G := by
    dsimp only [F, G]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  have hG : 0 ≤ G := by
    have hh := hbounds.1 n
    change 0 ≤ F (max (r : ℝ) (min (N / 3) N)) - F (r : ℝ) at hh
    rw [min_eq_left (by linarith only [hN] : N / 3 ≤ N), max_eq_right hrcap, hgap] at hh
    exact hh
  have hV (x : BitString n) : 0 ≤ V x := hbounds.1 (zeroCount x)
  have hzero (x : BitString n) (hx : x ∈ target) : V x = 0 := by
    have hpart := oneCount_add_zeroCount x
    have hxc : k ≤ oneCount x := hx
    have hz : zeroCount x ≤ r := by dsimp only [r]; omega
    exact hbounds.2.1 _ (by exact_mod_cast hz)
  have hstep (x : BitString n) : (∑ y : BitString n, P x y * (V x - V y)) ≤ D := by
    change (∑ y : BitString n, onePlusOneTransition p oneMaxReal x y *
      (Phi (zeroCount x) - Phi (zeroCount y))) ≤ D
    rw [sourceComplement_expected_countTest p Phi]
    exact minOneMax_expectedClippedPotentialProgress_le_global (sourceComplement n x) (r : ℝ) hn hr hrcap
  have hpoint (x : BitString n) : ENNReal.ofReal (V x / D) ≤ runtimeSup P target x := by
    by_cases hx : x ∈ target
    · rw [hzero x hx, zero_div, ENNReal.ofReal_zero]
      exact bot_le
    · exact (proposed_genericFixedTarget_additiveDrift_runtimeLower P
        (onePlusOneTransition_stochastic hp0.le hp1.le oneMaxReal) target V hV hzero D hD
        (fun y _ => hstep y) x hx).trans_eq
        (runtimeSup_congr_target P target target (ds := fun y => Classical.propDecidable (y ∈ target)) rfl x)
  have hbad : epsilon ≤ Real.log N / N ^ 2 := by
    have hh := sourceT16_initial_badMass_le hn
    change (∑ x : BitString n, if (oneCount x : ℝ) < N / 3 then (1 : ℝ) else 0) / C ≤
      Real.log N / N ^ 2 at hh
    change (∑ x : BitString n, if (zeroCount x : ℝ) < N / 3 then (1 : ℝ) else 0) / C ≤
      Real.log N / N ^ 2
    rw [sourceComplement_sum_countTest (fun d => if (d : ℝ) < N / 3 then (1 : ℝ) else 0)]
    exact hh
  have hinitPoint (x : BitString n) : G * (1 - bad x) ≤ V x := by
    by_cases hx : (zeroCount x : ℝ) < N / 3
    · simpa only [bad, if_pos hx, sub_self, mul_zero] using hV x
    · have hax : N / 3 ≤ (zeroCount x : ℝ) := le_of_not_gt hx
      simp only [bad, if_neg hx, sub_zero, mul_one]
      change G ≤ F (max (r : ℝ) (min (N / 3) (zeroCount x : ℝ))) - F (r : ℝ)
      rw [min_eq_left hax, max_eq_right hrcap, hgap]
  have hsumInit : G * (C - ∑ x : BitString n, bad x) ≤ ∑ x : BitString n, V x := by
    have hh := Finset.sum_le_sum (fun x (_hx : x ∈ (Finset.univ : Finset (BitString n))) => hinitPoint x)
    have he : (∑ x : BitString n, G * (1 - bad x)) = G * (C - ∑ x : BitString n, bad x) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [C]
      ring
    rwa [he] at hh
  have hepsilon : epsilon * C = ∑ x : BitString n, bad x := div_mul_cancel₀ _ hC.ne'
  have havg : (1 - epsilon) * G ≤ (∑ x : BitString n, V x) / C := by
    apply (le_div_iff₀ hC).2
    calc
      _ = G * (C - epsilon * C) := by ring
      _ = G * (C - ∑ x : BitString n, bad x) := by rw [hepsilon]
      _ ≤ _ := hsumInit
  have havgEta : (1 - Real.log N / N ^ 2) * G ≤ (∑ x : BitString n, V x) / C :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hbad 1) hG).trans havg
  have hmeanScalar : (1 - Real.log N / N ^ 2) * Real.exp 1 * N * G ≤
      (∑ x : BitString n, V x / D) / C := by
    calc
      _ = ((1 - Real.log N / N ^ 2) * G) / D := by
        dsimp only [D]
        field_simp [(Real.exp_pos 1).ne', hNp.ne']
      _ ≤ ((∑ x : BitString n, V x) / C) / D := div_le_div_of_nonneg_right havgEta hD.le
      _ = _ := by rw [← Finset.sum_div]; ring
  have hcard : C = (2 : ℝ) ^ n := by
    simp only [C, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ ENNReal.ofReal ((∑ x : BitString n, V x / D) / C) := ENNReal.ofReal_le_ofReal hmeanScalar
    _ = ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, ENNReal.ofReal (V x / D)) := by
      rw [hcard, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
        ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hV x) hD.le)]
      simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum (fun x _ => hpoint x)) _

end ECRuntime
