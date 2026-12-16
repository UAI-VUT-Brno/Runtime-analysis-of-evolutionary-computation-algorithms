import ECRuntime.OneMaxSourceCappedDrift
import ECRuntime.RLSFixedTargetUniformBinomialFormula
import ECRuntime.BinomialHarmonicTargetCorrection

open scoped BigOperators
namespace ECRuntime

private theorem sourceInit_gaussian_le_delta_sq {N p : ℝ}
    (hN : 0 < N) (hL : 0 < Real.log N) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.exp (-8 * N / 81) ≤ (18 / (5 * (1 - p) ^ 2 * Real.log N)) ^ 2 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hq2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have hlogSq : (Real.log N) ^ 2 ≤ N := by
    have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log N / 2 by positivity)
    have hhalf : Real.log N ≤ Real.exp (Real.log N / 2) := by
      nlinarith [sq_nonneg (Real.log N - 2)]
    calc
      _ ≤ Real.exp (Real.log N / 2) ^ 2 := pow_le_pow_left₀ hL.le hhalf 2
      _ = Real.exp (Real.log N) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = N := Real.exp_log hN
  have hE : 8 * N / 81 ≤ Real.exp (8 * N / 81) := by
    have hh := Real.add_one_le_exp (8 * N / 81)
    linarith
  have hrecip : Real.exp (-8 * N / 81) ≤ 81 / (8 * N) := by
    calc
      _ = 1 / Real.exp (8 * N / 81) := by
        rw [show -8 * N / 81 = -(8 * N / 81) by ring, Real.exp_neg, one_div]
      _ ≤ 1 / (8 * N / 81) := one_div_le_one_div_of_le (by positivity) hE
      _ = _ := by field_simp
  have hcompare : 81 / (8 * N) ≤ (18 / (5 * Real.log N)) ^ 2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * N)
      (by positivity : 0 < (5 * Real.log N) ^ 2)).2
    nlinarith [hlogSq]
  have hdeltaLower : 18 / (5 * Real.log N) ≤ 18 / (5 * (1 - p) ^ 2 * Real.log N) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh := mul_le_mul_of_nonneg_right hq2 hL.le
    nlinarith
  exact hrecip.trans (hcompare.trans (pow_le_pow_left₀ (by positivity) hdeltaLower 2))

/-- Actual finite uniform initialization misses the source residual cap with
probability at most the squared source error. The literal ceiling is retained;
no asymptotic cutoff or mutation-rate lower bound is imposed. -/
theorem uniformBitString_sourceResidual_badMass_le {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlog : 0 < Real.log (n : ℝ))
    (hdelta : 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ)) < 1) :
    let a := n - ⌈(n : ℝ) - min ((n : ℝ) / Real.log (n : ℝ))
      (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊
    (∑ x : BitString n, if oneCount x < a then (1 : ℝ) else 0) /
      (Fintype.card (BitString n) : ℝ) ≤
        (18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ))) ^ 2 := by
  classical
  let N : ℝ := n
  let L : ℝ := Real.log N
  let m : ℝ := min (N / L) (1 / (p ^ 2 * N * L))
  let a : ℕ := n - ⌈N - m⌉₊
  have hL : 0 < L := hlog
  have hN : 0 < N := by
    have hh := (Real.log_pos_iff (Nat.cast_nonneg n)).1 hlog
    dsimp only [N]; linarith
  have hn : 0 < n := by dsimp only [N] at hN; exact_mod_cast hN
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hq2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have hD : 0 < 5 * (1 - p) ^ 2 * L := by positivity
  have hbudget : (18 : ℝ) < 5 * (1 - p) ^ 2 * L := by
    simpa only [one_mul] using (div_lt_iff₀ hD).1 hdelta
  have hqL := mul_le_mul_of_nonneg_right hq2 hL.le
  have hLbig : (18 / 5 : ℝ) < L := by nlinarith
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hc : ⌈N - m⌉₊ ≤ n := Nat.ceil_le.mpr (by change N - m ≤ N; linarith)
  have ham : (a : ℝ) ≤ m := by
    change ((n - ⌈N - m⌉₊ : ℕ) : ℝ) ≤ m
    rw [Nat.cast_sub hc]
    have hh := Nat.le_ceil (N - m)
    change N - (⌈N - m⌉₊ : ℝ) ≤ m
    linarith
  have haL : (a : ℝ) ≤ N / L := ham.trans (min_le_left _ _)
  have haBound : (a : ℝ) ≤ 5 * N / 18 := by
    have hh := (le_div_iff₀ hL).1 haL
    have ht := mul_le_mul_of_nonneg_left hLbig.le (show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a)
    nlinarith
  have han : a ≤ n := Nat.sub_le _ _
  have hcenter : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub han]
    change N / 2 ≤ N - (a : ℝ)
    linarith
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  change (∑ x : BitString n, if oneCount x < a then (1 : ℝ) else 0) /
    (Fintype.card (BitString n) : ℝ) ≤ (18 / (5 * (1 - p) ^ 2 * L)) ^ 2
  calc
    _ ≤ (∑ x : BitString n, if n - a ≤ zeroCount x then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
      rw [hcard]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : oneCount x < a
      · have hz : n - a ≤ zeroCount x := by have hh := oneCount_add_zeroCount x; omega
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
      binomial_upperTail_le_gaussian n (n - a) hn hcenter
    _ ≤ Real.exp (-8 * N / 81) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hN).2
      have hgap : 2 * N / 9 ≤ ((n - a : ℕ) : ℝ) - N / 2 := by
        rw [Nat.cast_sub han]
        change 2 * N / 9 ≤ N - (a : ℝ) - N / 2
        linarith
      have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * N / 9) hgap 2
      nlinarith only [hs]
    _ ≤ _ := sourceInit_gaussian_le_delta_sq hN hL hp0 hp1

end ECRuntime
