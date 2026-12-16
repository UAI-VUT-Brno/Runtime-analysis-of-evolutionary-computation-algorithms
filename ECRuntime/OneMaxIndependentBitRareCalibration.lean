import ECRuntime.OneMaxIndependentBitRareJump
import Mathlib.Analysis.Complex.Exponential

open scoped BigOperators
namespace ECRuntime

/-! P10: uniform source-threshold calibration of actual large-decrease mass.
Exponential tilting retains p without a polynomial lower bound on the rate. -/

private theorem factorialTerm_le_exp_tilt {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (k : ℕ) :
    a ^ k / (k.factorial : ℝ) ≤ Real.exp (a * Real.exp c - c * (k : ℝ)) := by
  have hcancel : Real.exp (-(c * (k : ℝ))) * (Real.exp c) ^ k = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [show -(c * (k : ℝ)) + (k : ℝ) * c = 0 by ring, Real.exp_zero]
  have hid : Real.exp (-(c * (k : ℝ))) *
      ((a * Real.exp c) ^ k / (k.factorial : ℝ)) = a ^ k / (k.factorial : ℝ) := by
    rw [mul_pow]
    calc
      _ = (Real.exp (-(c * (k : ℝ))) * (Real.exp c) ^ k) *
          (a ^ k / (k.factorial : ℝ)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  calc
    _ = Real.exp (-(c * (k : ℝ))) *
        ((a * Real.exp c) ^ k / (k.factorial : ℝ)) := hid.symm
    _ ≤ Real.exp (-(c * (k : ℝ))) * Real.exp (a * Real.exp c) :=
      mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp (a * Real.exp c) (mul_nonneg ha (Real.exp_pos c).le) k)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem exp_neg_two_np_le_failurePower {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (n : ℕ) :
    Real.exp (-2 * (n : ℝ) * p) ≤ (1 - p) ^ n := by
  have hq : 0 < 1 - p := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hq
  have hid : 1 - (1 - p)⁻¹ = -p / (1 - p) := by
    field_simp [hq.ne']
    ring
  have hfrac : p / (1 - p) ≤ 2 * p := by
    apply (div_le_iff₀ hq).2
    have hh := mul_nonneg hp0 (show 0 ≤ 1 - 2 * p by linarith)
    nlinarith only [hh]
  rw [hid] at hlog
  rw [neg_div] at hlog
  have hlower : -2 * p ≤ Real.log (1 - p) := by linarith
  have he : Real.exp ((n : ℝ) * Real.log (1 - p)) = (1 - p) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  rw [← he]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlower)]

private theorem factorialTail_calibrated {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (i : ℕ)
    (hcut : Real.exp 12 ≤ Real.log (n : ℝ))
    (hi : max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2 ≤ (i : ℝ)) :
    let k := ⌊(i : ℝ) / Real.log (n : ℝ)⌋₊
    (n : ℝ) * p * ((n : ℝ) * p) ^ k / ((k + 1).factorial : ℝ) ≤
      p * (1 - p) ^ n / (n : ℝ) ^ 3 := by
  let N : ℝ := n
  let L : ℝ := Real.log N
  let a : ℝ := N * p
  let A : ℝ := max a 1
  let k : ℕ := ⌊(i : ℝ) / L⌋₊
  change N * p * a ^ k / ((k + 1).factorial : ℝ) ≤ p * (1 - p) ^ n / N ^ 3
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have ha : 0 ≤ a := mul_nonneg hN.le hp0
  have hA1 : 1 ≤ A := le_max_right a 1
  have haA : a ≤ A := le_max_left a 1
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA1
  have hEL : Real.exp 12 ≤ L := hcut
  have hL2 : 2 ≤ L := by
    have hh := Real.add_one_le_exp (12 : ℝ)
    linarith
  have hL : 0 < L := by linarith
  have hi' : A * L ^ 2 ≤ (i : ℝ) := hi
  have hdiv : A * L ≤ (i : ℝ) / L := by
    apply (le_div_iff₀ hL).2
    nlinarith only [hi']
  have hfloor : (i : ℝ) / L < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hAL : 2 ≤ A * L := by
    have hh := mul_nonneg (sub_nonneg.mpr hA1) hL.le
    nlinarith only [hh, hL2]
  have hk : A * L / 2 ≤ (k : ℝ) := by linarith only [hdiv, hfloor, hAL]
  have haL : a * Real.exp 12 ≤ A * L := mul_le_mul haA hEL (Real.exp_pos _).le hA0
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hfacpos : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hterm : a ^ k / ((k + 1).factorial : ℝ) ≤ Real.exp (-5 * A * L) := by
    calc
      _ ≤ a ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg ha k) hfacpos hfac
      _ ≤ Real.exp (a * Real.exp 12 - 12 * (k : ℝ)) := factorialTerm_le_exp_tilt ha 12 k
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [haL, hk])
  have hscalar : N * Real.exp (-5 * A * L) ≤ Real.exp (-2 * a) / N ^ 3 := by
    apply (le_div_iff₀ (pow_pos hN 3)).2
    have hfour : Real.exp ((4 : ℝ) * L) = N ^ 4 := by
      simpa [L, Real.exp_log hN] using (Real.exp_nat_mul (Real.log N) 4)
    have horder : (4 - 5 * A) * L ≤ -2 * a := by
      have hA : A ≤ 5 * A - 4 := by linarith only [hA1]
      have hh := mul_le_mul_of_nonneg_right hA hL.le
      have hh2 := mul_le_mul_of_nonneg_left hL2 hA0
      nlinarith only [hh, hh2, haA]
    calc
      (N * Real.exp (-5 * A * L)) * N ^ 3 = N ^ 4 * Real.exp (-5 * A * L) := by ring
      _ = Real.exp ((4 : ℝ) * L) * Real.exp (-5 * A * L) := by rw [hfour]
      _ = Real.exp ((4 - 5 * A) * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr horder
  have hqpow : Real.exp (-2 * a) ≤ (1 - p) ^ n := by
    simpa only [a, N, mul_assoc] using exp_neg_two_np_le_failurePower hp0 hpHalf n
  calc
    N * p * a ^ k / ((k + 1).factorial : ℝ) =
        a * (a ^ k / ((k + 1).factorial : ℝ)) := by dsimp only [a]; ring
    _ ≤ a * Real.exp (-5 * A * L) := mul_le_mul_of_nonneg_left hterm ha
    _ = p * (N * Real.exp (-5 * A * L)) := by dsimp only [a]; ring
    _ ≤ p * (Real.exp (-2 * a) / N ^ 3) := mul_le_mul_of_nonneg_left hscalar hp0
    _ ≤ p * ((1 - p) ^ n / N ^ 3) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqpow (pow_nonneg hN.le 3)) hp0
    _ = _ := by ring

/-- The actual selected OneMax large-jump probability is rate-sensitive and
uniformly negligible above the source logarithmic lower threshold. The eventual
dimension cutoff is uniform in the mutation rate and the parent state. -/
theorem minOneMax_largeDecrease_eventually_le_rateFailurePower :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      ∀ x : BitString n,
      max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2 ≤ (oneCount x : ℝ) →
      finiteEventMass
        (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x)
        (fun y : BitString n =>
          ⌊(oneCount x : ℝ) / Real.log (n : ℝ)⌋₊ + 1 ≤ oneCount x - oneCount y) ≤
        p * (1 - p) ^ n / (n : ℝ) ^ 3 := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcut : ∀ᶠ n : ℕ in Filter.atTop, Real.exp 12 ≤ Real.log (n : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop (Real.exp 12))
  filter_upwards [hcut, Filter.eventually_ge_atTop (1 : ℕ)] with n hcut hn
  intro p hp0 hpHalf x hi
  have hp1 : p ≤ 1 := by linarith
  let k : ℕ := ⌊(oneCount x : ℝ) / Real.log (n : ℝ)⌋₊
  have htail := minOneMax_largeDecrease_mass_le hp0.le hp1 x (k + 1) (by omega)
  have htail' : finiteEventMass
      (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x)
      (fun y : BitString n => k + 1 ≤ oneCount x - oneCount y) ≤
      (n : ℝ) * p * ((n : ℝ) * p) ^ k / ((k + 1).factorial : ℝ) := by
    simpa only [Nat.add_sub_cancel] using htail
  exact htail'.trans (factorialTail_calibrated (by omega) hp0.le hpHalf (oneCount x) hcut hi)

end ECRuntime
