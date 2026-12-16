import ECRuntime.OneMaxUnaryFixedTargetHarmonic
import ECRuntime.RLSFixedTargetUniformBinomialFormula
import ECRuntime.BinomialHarmonicTargetCorrection

open scoped BigOperators ENNReal

namespace ECRuntime

/-! Exact finite uniform-start OneMax upper bound. The positive-part
decomposition and binomial fibre counting discharge the averaging identity.
Runtime counts mutation iterations, excluding the initial evaluation. -/

/-- The truncated harmonic binomial mean equals the full mean minus the target
harmonic value plus the actual nonnegative target-tail correction. -/
private theorem binomial_truncated_harmonic_decomposition
    (n k : ℕ) (hk : k ≤ n) :
    (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) *
      (if d ≤ n - k then 0 else harmonicReal d - harmonicReal (n - k))) / (2 : ℝ) ^ n =
      (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) /
        (2 : ℝ) ^ n - harmonicReal (n - k) +
        binomialHarmonicUpperTargetCorrection n k := by
  classical
  let f : ℕ → ℝ := fun d => (Nat.choose n d : ℝ) *
    (if d ≤ n - k then harmonicReal (n - k) - harmonicReal d else 0)
  have hcorrection :
      (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) *
        (if d ≤ n - k then harmonicReal (n - k) - harmonicReal d else 0)) =
        ∑ i ∈ Finset.Icc k n, (Nat.choose n i : ℝ) *
          (harmonicReal (n - k) - harmonicReal (n - i)) := by
    have hfilter : (Finset.range (n + 1)).filter (fun i => k ≤ i) = Finset.Icc k n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    calc
      _ = ∑ i ∈ Finset.range (n + 1), f (n - i) := by
        simpa only [f, Nat.add_sub_cancel_right] using
          (Finset.sum_range_reflect f (n + 1)).symm
      _ = ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) *
          (if k ≤ i then harmonicReal (n - k) - harmonicReal (n - i) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hcondition : n - i ≤ n - k ↔ k ≤ i := by omega
        simp only [f, Nat.choose_symm hin, hcondition]
      _ = ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k ≤ i),
          (Nat.choose n i : ℝ) * (harmonicReal (n - k) - harmonicReal (n - i)) := by
        simp only [Finset.sum_filter, mul_ite, mul_zero]
      _ = _ := by rw [hfilter]
  have hmass : (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ)) = (2 : ℝ) ^ n := by
    simpa only [one_pow, one_mul, mul_one, show (1 : ℝ) + 1 = 2 by norm_num]
      using (add_pow (1 : ℝ) 1 n).symm
  have hsplit :
      (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) *
        (if d ≤ n - k then 0 else harmonicReal d - harmonicReal (n - k))) =
        (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) -
          (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ)) * harmonicReal (n - k) +
          (∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) *
            (if d ≤ n - k then harmonicReal (n - k) - harmonicReal d else 0)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ n - k
    · simp only [if_pos hd]
      ring
    · simp only [if_neg hd]
      ring
  unfold binomialHarmonicUpperTargetCorrection
  rw [hsplit, hmass, hcorrection]
  field_simp [ne_of_gt (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]

namespace StaticUnaryUnbiasedMutation

/-- The actual ENNReal uniform-start OneMax mean has the exact finite harmonic
upper bound with a positive target-tail correction. The source singleton
probability is `q = law.oneBitMass / n`; initialization is counted separately. -/
theorem oneMaxUnary_uniformFixedTarget_runtimeMean_le
    {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (hn : 0 < n) (hp : 0 < law.oneBitMass) (k : ℕ) (hk : k ≤ n) :
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (law.transition oneMaxReal)
        ({y : BitString n | k ≤ oneMax y} : Set (BitString n)) x) ≤
      ENNReal.ofReal (((n : ℝ) / law.oneBitMass) *
        ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) * harmonicReal d) /
          (2 : ℝ) ^ n - harmonicReal (n - k) +
          binomialHarmonicUpperTargetCorrection n k)) := by
  classical
  let P : TransitionMatrix (BitString n) := law.transition oneMaxReal
  let target : Set (BitString n) := oneMaxEAZeroAtMost (n := n) (n - k)
  let c : ℝ := (n : ℝ) / law.oneBitMass
  let F : BitString n → ℝ := fun x => c * (if zeroCount x ≤ n - k then 0
    else harmonicReal (zeroCount x) - harmonicReal (n - k))
  have htarget : ({y : BitString n | k ≤ oneMax y} : Set (BitString n)) = target := by
    ext y
    change k ≤ oneCount y ↔ zeroCount y ≤ n - k
    have hpartition := oneCount_add_zeroCount y
    omega
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hp.le
  have hFnonneg : ∀ x : BitString n, 0 ≤ F x := by
    intro x
    by_cases hx : zeroCount x ≤ n - k
    · simp only [F, if_pos hx, mul_zero, le_refl]
    · have hr : n - k ≤ zeroCount x := by omega
      simpa only [F, if_neg hx] using
        mul_nonneg hc (sub_nonneg.mpr (harmonicReal_mono hr))
  have hpoint : ∀ x : BitString n, runtimeSup P target x ≤ ENNReal.ofReal (F x) := by
    intro x
    by_cases hx : zeroCount x ≤ n - k
    · have hxTarget : x ∈ target := by
        change oneMaxPotential x ≤ n - k
        exact hx
      have htruncated : ∀ t : ℕ, finiteHorizonRuntime P target t x = 0 := by
        intro t
        cases t with
        | zero => exact finiteHorizonRuntime_zero P target x
        | succ t => exact finiteHorizonRuntime_succ_of_mem P target t x hxTarget
      have hzero : runtimeSup P target x = 0 := by
        unfold runtimeSup
        simp only [htruncated, ENNReal.ofReal_zero, iSup_const]
      simp only [hzero, F, if_pos hx, mul_zero, ENNReal.ofReal_zero, le_refl]
    · have hr : n - k ≤ oneMaxPotential x := by
        change n - k ≤ zeroCount x
        omega
      simpa only [P, target, F, c, oneMaxPotential, if_neg hx] using
        law.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic hn hp (n - k) x hr
  have hnormalize : ((2 : ENNReal) ^ n)⁻¹ * ENNReal.ofReal (∑ x : BitString n, F x) =
      ENNReal.ofReal ((∑ x : BitString n, F x) / (2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]
    simp only [ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  calc
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (law.transition oneMaxReal)
        ({y : BitString n | k ≤ oneMax y} : Set (BitString n)) x) =
      ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, runtimeSup P target x) := by
      apply congrArg (fun z : ENNReal => ((2 : ENNReal) ^ n)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro x _
      exact runtimeSup_congr_target P _ target htarget x
    _ ≤ ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, ENNReal.ofReal (F x)) :=
      mul_le_mul_right (Finset.sum_le_sum (fun x _ => hpoint x)) _
    _ = ((2 : ENNReal) ^ n)⁻¹ * ENNReal.ofReal (∑ x : BitString n, F x) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hFnonneg x)]
    _ = ENNReal.ofReal ((∑ x : BitString n, F x) / (2 : ℝ) ^ n) := hnormalize
    _ = ENNReal.ofReal (c * ((∑ d ∈ Finset.range (n + 1), (Nat.choose n d : ℝ) *
        (if d ≤ n - k then 0 else harmonicReal d - harmonicReal (n - k))) /
          (2 : ℝ) ^ n)) := by
      congr 1
      dsimp only [F]
      rw [← Finset.mul_sum, stage260_sum_by_zeroCount n
        (fun d => if d ≤ n - k then 0 else harmonicReal d - harmonicReal (n - k))]
      ring
    _ = ENNReal.ofReal (c * ((∑ d ∈ Finset.range (n + 1),
        (Nat.choose n d : ℝ) * harmonicReal d) / (2 : ℝ) ^ n -
          harmonicReal (n - k) + binomialHarmonicUpperTargetCorrection n k)) := by
      rw [binomial_truncated_harmonic_decomposition n k hk]
    _ = _ := rfl

end StaticUnaryUnbiasedMutation
end ECRuntime
