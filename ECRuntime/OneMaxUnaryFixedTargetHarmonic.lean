import ECRuntime.OneMaxUnaryHarmonic
import ECRuntime.OneMaxEAAdmissibleTargetRuntimeMonotonicity

open scoped BigOperators ENNReal

namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07, arXiv:2004.09613v3 Theorem 5, worst-start branch. The actual
unary-unbiased mutation and elitist OneMax selection are retained, including
multi-bit improvements. Runtime counts mutation iterations, excluding the
initial fitness evaluation. The source singleton parameter is `q=p1/n`. -/

/-- An actual unary-unbiased OneMax process satisfies the truncated-harmonic
fixed-target upper bound, with no algorithm-specific drift premise. -/
theorem oneMaxUnary_fixedTarget_runtimeSup_le_harmonic
    {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (hn : 0 < n) (hp : 0 < law.oneBitMass)
    (r : ℕ) (x : BitString n) (hr : r ≤ oneMaxPotential x) :
    runtimeSup (law.transition oneMaxReal)
        (oneMaxEAZeroAtMost (n := n) r) x ≤
      ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
        (harmonicReal (oneMaxPotential x) - harmonicReal r)) := by
  classical
  let q : ℝ := law.oneBitMass / (n : ℝ)
  let R : BitString n → ℝ := fun y =>
    q⁻¹ * (harmonicReal (max (oneMaxPotential y) r) - harmonicReal r)
  have hq : 0 < q := div_pos hp (by exact_mod_cast hn)
  have hqinv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
  have hRnonneg : ∀ y, 0 ≤ R y := by
    intro y
    exact mul_nonneg hqinv
      (sub_nonneg.mpr (harmonicReal_mono (le_max_right _ _)))
  have hR : IsRuntimeSuperSolution (law.transition oneMaxReal)
      (oneMaxEAZeroAtMost (n := n) r) R := by
    constructor
    · intro y hy
      have hyr : oneMaxPotential y ≤ r := hy
      simp only [R, max_eq_right hyr, sub_self, mul_zero]
    · intro y hy
      have hyr : r < oneMaxPotential y := by
        change ¬ oneMaxPotential y ≤ r at hy
        exact Nat.lt_of_not_ge hy
      have hypos : 0 < (oneMaxPotential y : ℝ) := by
        exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hyr)
      let d : ℝ := q⁻¹ * (oneMaxPotential y : ℝ)⁻¹
      have hd : 0 ≤ d := mul_nonneg hqinv (inv_nonneg.mpr hypos.le)
      have hAll : ∀ mask : MutationMask n,
          R (selectedAfterMask oneMaxReal y mask) ≤ R y := by
        intro mask
        apply mul_le_mul_of_nonneg_left _ hqinv
        apply sub_le_sub_right
        exact harmonicReal_mono
          (max_le_max (oneMaxPotential_selectedAfterMask_le y mask) le_rfl)
      have hEvent : ∀ mask : MutationMask n,
          oneMaxPotential (selectedAfterMask oneMaxReal y mask) < oneMaxPotential y →
          R (selectedAfterMask oneMaxReal y mask) + d ≤ R y := by
        intro mask hmask
        have hmax : max (oneMaxPotential (selectedAfterMask oneMaxReal y mask)) r <
            oneMaxPotential y := (max_lt_iff).2 ⟨hmask, hyr⟩
        have hh := harmonicReal_add_inv_le_of_lt hmax
        have hscaled := mul_le_mul_of_nonneg_left
          (sub_le_sub_right hh (harmonicReal r)) hqinv
        calc
          R (selectedAfterMask oneMaxReal y mask) + d =
              q⁻¹ * ((harmonicReal
                (max (oneMaxPotential (selectedAfterMask oneMaxReal y mask)) r) +
                (oneMaxPotential y : ℝ)⁻¹) - harmonicReal r) := by
                  dsimp only [R, d]
                  ring
          _ ≤ q⁻¹ * (harmonicReal (oneMaxPotential y) - harmonicReal r) := hscaled
          _ = R y := by simp only [R, max_eq_left hyr.le]
      have hweighted := weightedExpectation_add_eventMass_mul_le law.weight
        (fun mask : MutationMask n =>
          oneMaxPotential (selectedAfterMask oneMaxReal y mask) < oneMaxPotential y)
        (fun mask => R (selectedAfterMask oneMaxReal y mask))
        (R y) d law.weight_nonneg law.weight_sum hAll hEvent
      have hdq : d * ((oneMaxPotential y : ℝ) * q) = 1 := by
        dsimp only [d]
        calc
          q⁻¹ * (oneMaxPotential y : ℝ)⁻¹ * ((oneMaxPotential y : ℝ) * q) =
              (q⁻¹ * q) * ((oneMaxPotential y : ℝ)⁻¹ * (oneMaxPotential y : ℝ)) := by ring
          _ = 1 := by simp [ne_of_gt hq, ne_of_gt hypos]
      have hmass : 1 ≤ d * finiteEventMass law.weight
          (fun mask : MutationMask n =>
            oneMaxPotential (selectedAfterMask oneMaxReal y mask) < oneMaxPotential y) := by
        calc
          1 = d * ((oneMaxPotential y : ℝ) * q) := hdq.symm
          _ ≤ d * finiteEventMass law.weight
              (fun mask : MutationMask n =>
                oneMaxPotential (selectedAfterMask oneMaxReal y mask) < oneMaxPotential y) :=
            mul_le_mul_of_nonneg_left (law.oneMaxUnary_progress_mass_lower_bound hn y) hd
      have hEV : expectedValueAfter (law.transition oneMaxReal) R y =
          ∑ mask : MutationMask n, law.weight mask * R (selectedAfterMask oneMaxReal y mask) := by
        change (∑ z : BitString n,
          pushforwardWeight law.weight (selectedAfterMask oneMaxReal y) z * R z) = _
        exact pushforwardWeight_expectation law.weight (selectedAfterMask oneMaxReal y) R
      rw [hEV]
      linarith [hweighted, hmass]
  have hbound := runtimeSup_le_of_superSolution (law.transition oneMaxReal)
    (oneMaxEAZeroAtMost (n := n) r) (law.transition_stochastic oneMaxReal) R hRnonneg hR x
  simpa only [R, q, inv_div, max_eq_left hr] using hbound

/-- Theorem 5's worst-start harmonic bound for the actual target `OneMax≥k`,
in mutation iterations, for every static unary-unbiased law with positive one-bit mass. -/
theorem oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic
    {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (hn : 0 < n) (hp : 0 < law.oneBitMass) (k : ℕ) (hk : k ≤ n) :
    runtimeSup (law.transition oneMaxReal)
        ({x : BitString n | k ≤ oneMax x} : Set (BitString n)) (allZeros n) ≤
      ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
        (harmonicReal n - harmonicReal (n - k))) := by
  classical
  have htarget : ({x : BitString n | k ≤ oneMax x} : Set (BitString n)) =
      oneMaxEAZeroAtMost (n := n) (n - k) := by
    ext x
    change k ≤ oneCount x ↔ zeroCount x ≤ n - k
    have hpartition := oneCount_add_zeroCount x
    omega
  have hstart : n - k ≤ oneMaxPotential (allZeros n) := by
    simpa only [oneMaxPotential, zeroCount_allZeros] using Nat.sub_le n k
  calc
    runtimeSup (law.transition oneMaxReal)
        ({x : BitString n | k ≤ oneMax x} : Set (BitString n)) (allZeros n) =
      runtimeSup (law.transition oneMaxReal)
        (oneMaxEAZeroAtMost (n := n) (n - k)) (allZeros n) :=
      runtimeSup_congr_target (law.transition oneMaxReal) _ _ htarget _
    _ ≤ ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
        (harmonicReal n - harmonicReal (n - k))) := by
      simpa only [oneMaxPotential, zeroCount_allZeros] using
        law.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic hn hp (n - k) (allZeros n) hstart

end StaticUnaryUnbiasedMutation
end ECRuntime
