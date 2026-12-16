import ECRuntime.FitnessLevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace ECRuntime

/-! The random-initialization branch of Theorem 5 of arXiv:2004.09613v3
requires control of the harmonic cost removed by target truncation.
The concentration estimate is derived from finite binomial sums. -/

/-- The finite harmonic correction caused by truncating the uniform-start
binomial average at target fitness `k`. -/
noncomputable def binomialHarmonicUpperTargetCorrection (n k : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc k n,
    (Nat.choose n i : ℝ) *
      (harmonicReal (n - k) - harmonicReal (n - i))) / (2 : ℝ) ^ n

/-- The centered exponential transform of a finite binomial row is a
power of the hyperbolic cosine. -/
private theorem binomial_centered_exp_sum (n : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) *
        Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) / (2 : ℝ) ^ n =
      Real.cosh u ^ n := by
  have hsum :
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) *
          Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) =
        (Real.exp u + Real.exp (-u)) ^ n := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hterm :
        Real.exp u ^ i * Real.exp (-u) ^ (n - i) =
          Real.exp (u * (2 * (i : ℝ) - (n : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hin]
      ring
    rw [← hterm]
    ring
  rw [hsum, Real.cosh_eq, div_pow]

/-- Exponential weighting gives a finite binomial Gaussian tail bound,
without assuming a probability-space concentration theorem. -/
theorem binomial_upperTail_le_gaussian
    (n k : ℕ) (hn : 0 < n)
    (hcenter : (n : ℝ) / 2 ≤ (k : ℝ)) :
    (∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ)) / (2 : ℝ) ^ n ≤
      Real.exp (-2 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) := by
  let a : ℝ := (k : ℝ) - (n : ℝ) / 2
  let u : ℝ := 2 * a / (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := sub_nonneg.mpr hcenter
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) ha) hnR.le
  have hpoint : ∀ i ∈ Finset.Icc k n,
      (Nat.choose n i : ℝ) ≤
        Real.exp (-2 * u * a) *
          ((Nat.choose n i : ℝ) * Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) := by
    intro i hi
    have hki : (k : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hgap : 0 ≤ 2 * (i : ℝ) - (n : ℝ) - 2 * a := by
      dsimp only [a]
      linarith
    have hnonneg : 0 ≤ -2 * u * a + u * (2 * (i : ℝ) - (n : ℝ)) := by
      nlinarith [mul_nonneg hu hgap]
    have hexp : (1 : ℝ) ≤ Real.exp (-2 * u * a) *
        Real.exp (u * (2 * (i : ℝ) - (n : ℝ))) := by
      simpa only [Real.exp_zero, Real.exp_add] using
        (Real.exp_le_exp.mpr hnonneg)
    calc
      (Nat.choose n i : ℝ) = (Nat.choose n i : ℝ) * 1 := by ring
      _ ≤ (Nat.choose n i : ℝ) * (Real.exp (-2 * u * a) *
          Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      _ = Real.exp (-2 * u * a) *
          ((Nat.choose n i : ℝ) * Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) := by ring
  have hfirst :
      (∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ)) ≤
        Real.exp (-2 * u * a) * ∑ i ∈ Finset.Icc k n,
          (Nat.choose n i : ℝ) * Real.exp (u * (2 * (i : ℝ) - (n : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hsubset : Finset.Icc k n ⊆ Finset.range (n + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hsecond :
      (∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ) *
        Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) ≤
        ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) *
          Real.exp (u * (2 * (i : ℝ) - (n : ℝ))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro i _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hraw := hfirst.trans
    (mul_le_mul_of_nonneg_left hsecond (Real.exp_pos _).le)
  have htail :
      (∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ)) / (2 : ℝ) ^ n ≤
        Real.exp (-2 * u * a) * Real.cosh u ^ n := by
    calc
      _ ≤ (Real.exp (-2 * u * a) * ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℝ) * Real.exp (u * (2 * (i : ℝ) - (n : ℝ)))) /
            (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hraw (by positivity)
      _ = Real.exp (-2 * u * a) * Real.cosh u ^ n := by
        rw [mul_div_assoc, binomial_centered_exp_sum]
  calc
    _ ≤ Real.exp (-2 * u * a) * Real.cosh u ^ n := htail
    _ ≤ Real.exp (-2 * u * a) * Real.exp (u ^ 2 / 2) ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) n)
        (Real.exp_pos _).le
    _ = Real.exp (-2 * a ^ 2 / (n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp only [u]
      field_simp [ne_of_gt hnR]
      ring
    _ = _ := rfl

/-- The truncated harmonic binomial correction is nonnegative and has a
finite Gaussian bound. Half-dimension uses real division, also for odd `n`. -/
theorem binomialHarmonicUpperTargetCorrection_bounds
    (n k : ℕ) (hn : 0 < n)
    (hcenter : (n : ℝ) / 2 ≤ (k : ℝ)) :
    0 ≤ binomialHarmonicUpperTargetCorrection n k ∧
      binomialHarmonicUpperTargetCorrection n k ≤
        harmonicReal n * Real.exp (-2 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) := by
  have htermNonneg : ∀ i ∈ Finset.Icc k n,
      0 ≤ (Nat.choose n i : ℝ) *
        (harmonicReal (n - k) - harmonicReal (n - i)) := by
    intro i hi
    have hsub : n - i ≤ n - k := Nat.sub_le_sub_left (Finset.mem_Icc.mp hi).1 n
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (harmonicReal_mono hsub))
  have hsum :
      (∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ) *
        (harmonicReal (n - k) - harmonicReal (n - i))) ≤
        harmonicReal n * ∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hH : harmonicReal (n - k) ≤ harmonicReal n :=
      harmonicReal_mono (Nat.sub_le n k)
    have hgap : harmonicReal (n - k) - harmonicReal (n - i) ≤ harmonicReal n := by
      linarith [harmonicReal_nonneg (n - i)]
    calc
      (Nat.choose n i : ℝ) * (harmonicReal (n - k) - harmonicReal (n - i)) ≤
          (Nat.choose n i : ℝ) * harmonicReal n :=
        mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
      _ = harmonicReal n * (Nat.choose n i : ℝ) := by ring
  constructor
  · exact div_nonneg (Finset.sum_nonneg htermNonneg) (by positivity)
  · calc
      binomialHarmonicUpperTargetCorrection n k ≤
          (harmonicReal n * ∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ)) /
            (2 : ℝ) ^ n := div_le_div_of_nonneg_right hsum (by positivity)
      _ = harmonicReal n * ((∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ)) /
          (2 : ℝ) ^ n) := by ring
      _ ≤ harmonicReal n * Real.exp
          (-2 * ((k : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (binomial_upperTail_le_gaussian n k hn hcenter)
          (harmonicReal_nonneg n)

end ECRuntime
