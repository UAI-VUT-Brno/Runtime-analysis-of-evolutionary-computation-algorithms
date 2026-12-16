import ECRuntime.OneMaxIndependentBitHarmonicDrift
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
namespace ECRuntime

private theorem sourceResidual_rounding (n : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hmn : m ≤ (n : ℝ)) :
    n - ⌈(n : ℝ) - m⌉₊ = ⌊m⌋₊ := by
  have hc : ⌈(n : ℝ) - m⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  have hlow := Nat.le_ceil ((n : ℝ) - m)
  have hupp := Nat.ceil_lt_add_one (sub_nonneg.mpr hmn)
  symm
  apply (Nat.floor_eq_iff hm).2
  rw [Nat.cast_sub hc]
  constructor <;> linarith

private theorem sourceResidual_products (N I p L : ℝ)
    (hN : 0 < N) (hI : 0 ≤ I) (hp : 0 < p) (hL : 0 < L)
    (hi : I ≤ min (N / L) (1 / (p ^ 2 * N * L))) :
    I * p ≤ 1 / L ∧ N * I * p ^ 2 ≤ 1 / L := by
  have hi1 := hi.trans (min_le_left _ _)
  have hi2 := hi.trans (min_le_right _ _)
  have hd : 0 < p ^ 2 * N * L := by positivity
  have hprod : N * I * p ^ 2 ≤ 1 / L := by
    have hh := (le_div_iff₀ hd).1 hi2
    apply (le_div_iff₀ hL).2
    nlinarith only [hh]
  refine ⟨?_, hprod⟩
  by_cases hnp : N * p ≤ 1
  · calc
      I * p ≤ N / L * p := mul_le_mul_of_nonneg_right hi1 hp.le
      _ = N * p / L := by ring
      _ ≤ 1 / L := div_le_div_of_nonneg_right hnp hL.le
  · have hnp1 : 1 ≤ N * p := le_of_not_ge hnp
    have hh := mul_le_mul_of_nonneg_right hnp1 (mul_nonneg hI hp.le)
    nlinarith only [hh, hprod]

private theorem exp_chord_source {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + (9 / 5 : ℝ) * z := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hz1) hz0 (show (1 - z) + z = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
  have he : Real.exp 1 ≤ (14 / 5 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right he hz0]

/-- Actual harmonic drift with the source ceiling and exact18/5 excess.
This is the nontrivial excess-below-one case; capped targets and initialization
are separate obligations. No harmonic-drift or rounding premise is assumed. -/
theorem minOneMax_source_harmonicDrift_le {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlog : 0 < Real.log (n : ℝ))
    (hdelta : 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ)) < 1)
    (x : BitString n)
    (hi : oneCount x ≤ n - ⌈(n : ℝ) -
      min ((n : ℝ) / Real.log (n : ℝ))
        (1 / (p ^ 2 * (n : ℝ) * Real.log (n : ℝ)))⌉₊) :
    (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ≤
      p * (1 - p) ^ (n - 1) *
        (1 + 18 / (5 * (1 - p) ^ 2 * Real.log (n : ℝ))) := by
  let N : ℝ := n
  let I : ℝ := oneCount x
  let L : ℝ := Real.log N
  let q : ℝ := 1 - p
  let m : ℝ := min (N / L) (1 / (p ^ 2 * N * L))
  let w : ℝ := p / q + (N - I) * (p / q) ^ 2
  let z : ℝ := I * w
  have hN : 0 < N := by
    have hh : 1 < (n : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg n)).1 hlog
    dsimp only [N]; linarith
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hIN : I ≤ N := by dsimp only [I, N]; exact_mod_cast oneCount_le x
  have hL : 0 < L := hlog
  have hq : 0 < q := sub_pos.mpr hp1
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hD : 0 < 5 * q ^ 2 * L := by positivity
  have hdelta' : 18 / (5 * q ^ 2 * L) < 1 := hdelta
  have hbudget := (div_lt_iff₀ hD).1 hdelta'
  have hL1 : 1 ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hq2 hL.le]
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hmN : m ≤ N := by
    exact (min_le_left _ _).trans ((div_le_self hN.le hL1))
  have hround : n - ⌈N - m⌉₊ = ⌊m⌋₊ := sourceResidual_rounding n hm0 hmN
  have hic : oneCount x ≤ ⌊m⌋₊ := by simpa only [N, m, L] using hi.trans_eq hround
  have him : I ≤ m := (show I ≤ (⌊m⌋₊ : ℝ) by dsimp only [I]; exact_mod_cast hic).trans (Nat.floor_le hm0)
  obtain ⟨hip, hnip⟩ := sourceResidual_products N I p L hN hI hp0 hL him
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hz0 : 0 ≤ z := mul_nonneg hI hw
  have hzbound : z ≤ 2 / (q ^ 2 * L) := by
    have hfirst : I * p / q ≤ 1 / (q ^ 2 * L) := by
      calc
        _ ≤ (1 / L) / q := div_le_div_of_nonneg_right hip hq.le
        _ ≤ 1 / (q ^ 2 * L) := by
          apply (div_le_div_iff₀ hq (by positivity : 0 < q ^ 2 * L)).2
          have hqL : q * L ≤ L := mul_le_of_le_one_left hL.le hq1
          field_simp [hL.ne']
          nlinarith
    have hsecond : I * (N - I) * p ^ 2 / q ^ 2 ≤ 1 / (q ^ 2 * L) := by
      have hh : I * (N - I) * p ^ 2 ≤ N * I * p ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg I) (sq_nonneg p)]
      calc
        _ ≤ (1 / L) / q ^ 2 := div_le_div_of_nonneg_right (hh.trans hnip) (sq_nonneg q)
        _ = _ := by field_simp
    have hid : z = I * p / q + I * (N - I) * p ^ 2 / q ^ 2 := by
      dsimp only [z, w]; rw [div_pow]; ring
    rw [hid]
    calc
      _ ≤ 1 / (q ^ 2 * L) + 1 / (q ^ 2 * L) := add_le_add hfirst hsecond
      _ = _ := by ring
  have hz1 : z ≤ 1 := by
    have hh : 2 / (q ^ 2 * L) < 1 := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    exact (hzbound.trans_lt hh).le
  have hpow : (1 + w) ^ oneCount x ≤ Real.exp z := by
    calc
      _ ≤ Real.exp w ^ oneCount x :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp w) _
      _ = Real.exp z := by rw [← Real.exp_nat_mul]
  have hscalar : (1 + w) ^ oneCount x ≤ 1 + 18 / (5 * q ^ 2 * L) := by
    calc
      _ ≤ 1 + (9 / 5 : ℝ) * z := hpow.trans (exp_chord_source hz0 hz1)
      _ ≤ 1 + (9 / 5 : ℝ) * (2 / (q ^ 2 * L)) := by linarith
      _ = _ := by field_simp; ring
  have hbase := (minOneMax_expectedHarmonicProgress_le hp0 hp1 x).2
  have hcast : ((n - oneCount x : ℕ) : ℝ) = N - I := by
    simp only [N, I, Nat.cast_sub (oneCount_le x)]
  rw [hcast] at hbase
  have hform : 1 + p / q + (N - I) * (p / q) ^ 2 = 1 + w := by dsimp only [w]; ring
  change _ ≤ p * q ^ (n - 1) * (1 + p / q + (N - I) * (p / q) ^ 2) ^ oneCount x at hbase
  rw [hform] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left hscalar (by positivity))

end ECRuntime
