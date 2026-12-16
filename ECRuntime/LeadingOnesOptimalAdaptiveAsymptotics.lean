import ECRuntime.LeadingOnesOptimalAdaptiveSchedule
import ECRuntime.LeadingOnesOptimalRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib

open scoped BigOperators
open Filter Asymptotics
namespace ECRuntime

/-! P01: the actual optimal adaptive schedule, including `p₀=1`, has
quadratic leading runtime coefficient `exp(1)/4`. Mathlib's partial-sum
little-o theorem supplies the analytic summation step. -/

/-- Exact reciprocal exit probability for the optimal schedule. -/
private noncomputable def adaptiveOptimalResidenceTerm (i : ℕ) : ℝ :=
  (((i + 1 : ℕ) : ℝ) ^ (i + 1)) / (i : ℝ) ^ i

/-- The normalized level cost is the classical exponential-limit sequence. -/
private theorem adaptiveOptimalResidenceTerm_ratio (i : ℕ) :
    adaptiveOptimalResidenceTerm i / ((i : ℝ) + 1) = (1 + 1 / (i : ℝ)) ^ i := by
  by_cases hi : i = 0
  · simp [hi, adaptiveOptimalResidenceTerm]
  · have hn : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    have hs : (i : ℝ) + 1 ≠ 0 := by positivity
    have hbase : 1 + 1 / (i : ℝ) = ((i : ℝ) + 1) / (i : ℝ) := by
      field_simp [hn]
    rw [hbase, div_pow]
    unfold adaptiveOptimalResidenceTerm
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    field_simp [hn, hs]

/-- The total linear level weight is a triangular number. -/
private theorem adaptiveLinearWeightSum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Partial-sum asymptotics of the exact optimal residence expression. -/
private theorem adaptiveOptimalFormula_normalized_tendsto :
    Tendsto (fun n : ℕ => ((1 / 2 : ℝ) *
      ∑ i ∈ Finset.range n, adaptiveOptimalResidenceTerm i) / (n : ℝ) ^ 2)
      atTop (nhds (Real.exp 1 / 4)) := by
  let e : ℝ := Real.exp 1
  let g : ℕ → ℝ := fun i => (i : ℝ) + 1
  let u : ℕ → ℝ := fun i => adaptiveOptimalResidenceTerm i - e * g i
  let G : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, g i
  let U : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, u i
  have hgpos (i : ℕ) : 0 < g i := by dsimp [g]; positivity
  have hquot : Tendsto (fun i : ℕ => adaptiveOptimalResidenceTerm i / g i)
      atTop (nhds e) := by
    simpa only [g, e, adaptiveOptimalResidenceTerm_ratio] using
      (Real.tendsto_one_add_div_pow_exp 1)
  have hdiff : Tendsto (fun i : ℕ => adaptiveOptimalResidenceTerm i / g i - e)
      atTop (nhds 0) := by
    simpa using hquot.sub (tendsto_const_nhds (x := e))
  have herrorQuot : Tendsto (fun i : ℕ => u i / g i) atTop (nhds 0) := by
    apply hdiff.congr
    intro i
    dsimp [u]
    field_simp [(hgpos i).ne']
  have herror : u =o[atTop] g := by
    apply (isLittleO_iff_tendsto (fun i hi => False.elim ((hgpos i).ne' hi))).2
    exact herrorQuot
  have hG (n : ℕ) : G n = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    simpa only [G, g] using adaptiveLinearWeightSum_eq n
  have hGt : Tendsto G atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    calc
      (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ G n := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [g]
        exact le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hsum : U =o[atTop] G := herror.sum_range (fun i => (hgpos i).le) hGt
  have hUratio : Tendsto (fun n : ℕ => U n / G n) atTop (nhds 0) :=
    hsum.tendsto_div_nhds_zero
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0))
  have hGnormalized : Tendsto (fun n : ℕ => G n / (n : ℝ) ^ 2)
      atTop (nhds (1 / 2 : ℝ)) := by
    have hsimple : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) / 2)
        atTop (nhds (1 / 2 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div_const 2
    apply hsimple.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : 0 < n := by omega
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    rw [hG n]
    field_simp [hnR]
  have hU (n : ℕ) : U n =
      (∑ i ∈ Finset.range n, adaptiveOptimalResidenceTerm i) - e * G n := by
    dsimp [U, u, G]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hlimit := ((hUratio.add (tendsto_const_nhds (x := e))).mul
    hGnormalized).const_mul (1 / 2 : ℝ)
  simp only [zero_add] at hlimit
  have hconstant : (1 / 2 : ℝ) * (e * (1 / 2)) = Real.exp 1 / 4 := by dsimp [e]; ring
  rw [hconstant] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hGn : G n ≠ 0 := by
    apply ne_of_gt
    rw [hG n]
    positivity
  rw [hU n]
  field_simp [hGn, hnR]
  ring

/-- The genuine uniform-start expected runtime of the reciprocal adaptive
LeadingOnes schedule has leading coefficient `exp(1)/4`, including its
rate-one endpoint at level zero. -/
theorem leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto :
    Tendsto (fun n : ℕ =>
      (((Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x).toReal) / (n : ℝ) ^ 2)
      atTop (nhds (Real.exp 1 / 4)) := by
  classical
  have hformula (n : ℕ) :
      ((Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x).toReal =
        (1 / 2 : ℝ) * ∑ i : Fin n, adaptiveOptimalResidenceTerm i.val := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, adaptiveOptimalResidenceTerm i.val := by
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i _
      dsimp [adaptiveOptimalResidenceTerm]
      positivity
    rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum n]
    exact ENNReal.toReal_ofReal hnonneg
  apply adaptiveOptimalFormula_normalized_tendsto.congr
  intro n
  rw [hformula n, Fin.sum_univ_eq_sum_range]

/-- The adaptive coefficient is strictly smaller than every positive fixed-scale
LeadingOnes coefficient, without numerical approximations. -/
theorem leadingOnesAdaptive_optimalCoefficient_lt_fixedRate
    (c : ℝ) (hc : 0 < c) :
    Real.exp 1 / 4 < leadingOnesFixedRateCoefficient c := by
  have hsinh : c / 2 < Real.sinh (c / 2) :=
    Real.self_lt_sinh_iff.mpr (half_pos hc)
  have hexpSquare : Real.exp (c / 2) * Real.exp (c / 2) = Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexpInverse : Real.exp (c / 2) * Real.exp (-(c / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hidentity :
      2 * Real.exp (c / 2) * Real.sinh (c / 2) = Real.exp c - 1 := by
    calc
      _ = Real.exp (c / 2) * (Real.exp (c / 2) - Real.exp (-(c / 2))) := by
        rw [Real.sinh_eq]
        ring
      _ = Real.exp c - 1 := by rw [mul_sub, hexpSquare, hexpInverse]
  have hgap : c * Real.exp (c / 2) < Real.exp c - 1 := by
    calc
      c * Real.exp (c / 2) = 2 * Real.exp (c / 2) * (c / 2) := by ring
      _ < 2 * Real.exp (c / 2) * Real.sinh (c / 2) :=
        mul_lt_mul_of_pos_left hsinh (by positivity)
      _ = Real.exp c - 1 := hidentity
  have htangent : c / 2 ≤ Real.exp (c / 2 - 1) := by
    linarith [Real.add_one_le_exp (c / 2 - 1)]
  have hlower : Real.exp 1 * (c / 2) ≤ Real.exp (c / 2) := by
    calc
      Real.exp 1 * (c / 2) ≤ Real.exp 1 * Real.exp (c / 2 - 1) :=
        mul_le_mul_of_nonneg_left htangent (Real.exp_pos 1).le
      _ = Real.exp (c / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  unfold leadingOnesFixedRateCoefficient
  apply (lt_div_iff₀ (by positivity : 0 < 2 * c ^ 2)).2
  calc
    (Real.exp 1 / 4) * (2 * c ^ 2) = c * (Real.exp 1 * (c / 2)) := by ring
    _ ≤ c * Real.exp (c / 2) := mul_le_mul_of_nonneg_left hlower hc.le
    _ < Real.exp c - 1 := hgap

/-- For every fixed positive mutation scale, the actual optimal adaptive
LeadingOnes mean is eventually strictly smaller than the fixed-rate mean.
The dimensional threshold may depend on the fixed scale. -/
theorem leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
            (leadingOnesTarget n) x) <
      ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup (onePlusOneTransition (scaledMutationRate c n)
            (leadingOnesReal (n := n))) (leadingOnesTarget n) x) := by
  classical
  have hcomparison :=
    leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto.eventually_lt
      (leadingOnes_scaled_fixedRate_limit c hc)
      (leadingOnesAdaptive_optimalCoefficient_lt_fixedRate c hc)
  obtain ⟨N, hN⟩ := exists_nat_gt c
  filter_upwards [hcomparison, eventually_ge_atTop N,
    eventually_ge_atTop (1 : ℕ)] with n hcomparison hnN hn1
  have hn : 0 < n := by omega
  have hcn : c < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hp0 : 0 < scaledMutationRate c n := scaledMutationRate_pos hc hn
  have hp1 : scaledMutationRate c n < 1 := scaledMutationRate_lt_one hn hcn
  let A : ENNReal :=
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x)
  let F : ENNReal :=
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (onePlusOneTransition (scaledMutationRate c n)
          (leadingOnesReal (n := n))) (leadingOnesTarget n) x)
  have hAfinite : A ≠ ⊤ := by
    dsimp [A]
    rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum n]
    exact ENNReal.ofReal_ne_top
  have hFformula : F = ENNReal.ofReal
      (leadingOnesUniformExpectedRuntimeFormula n (scaledMutationRate c n)) := by
    dsimp [F]
    rw [← leadingOnesUniformFirstHittingTimeExpectation_eq_runtimeSup_average
      n (scaledMutationRate c n) hp0.le hp1.le]
    exact leadingOnesUniformFirstHittingTimeExpectation_eq_formula hp0 hp1
  have hFnonneg :
      0 ≤ leadingOnesUniformExpectedRuntimeFormula n (scaledMutationRate c n) := by
    rw [leadingOnesUniformExpectedRuntimeFormula_eq]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _hi
    exact inv_nonneg.mpr
      (mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) i.val))
  have hFfinite : F ≠ ⊤ := by
    rw [hFformula]
    exact ENNReal.ofReal_ne_top
  have hnorm : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) 2
  have hnormalized : A.toReal / (n : ℝ) ^ 2 <
      leadingOnesUniformExpectedRuntimeFormula n (scaledMutationRate c n) /
        (n : ℝ) ^ 2 := hcomparison
  have hreal : A.toReal <
      leadingOnesUniformExpectedRuntimeFormula n (scaledMutationRate c n) :=
    (div_lt_div_iff_of_pos_right hnorm).1 hnormalized
  have hrealMeans : A.toReal < F.toReal := by
    rw [hFformula, ENNReal.toReal_ofReal hFnonneg]
    exact hreal
  change A < F
  exact (ENNReal.toReal_lt_toReal hAfinite hFfinite).1 hrealMeans

/-- Exact Taylor lower certificate at the lower root endpoint. -/
private theorem leadingOnes_exp_lower_rootEndpoint :
    (1229 / 250 : ℝ) < Real.exp (1593 / 1000) := by
  let x : ℝ := 1593 / 2000
  let S : ℝ := ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ)
  have hS : S ≤ Real.exp x := Real.sum_le_exp_of_nonneg (by norm_num [x]) 6
  have hS0 : 0 ≤ S := by norm_num [S, x, Finset.sum_range_succ, Nat.factorial]
  have hnum : (1229 / 250 : ℝ) < S ^ 2 := by
    norm_num [S, x, Finset.sum_range_succ, Nat.factorial]
  calc
    (1229 / 250 : ℝ) < S ^ 2 := hnum
    _ ≤ Real.exp x ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ = Real.exp (1593 / 1000) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num [x]

/-- Exact Taylor/remainder upper certificate at the upper root endpoint. -/
private theorem leadingOnes_exp_upper_rootEndpoint :
    Real.exp (797 / 500) < (1231 / 250 : ℝ) := by
  let x : ℝ := 797 / 1000
  let S : ℝ := ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ)
  let B : ℝ := S + x ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6)
  have hB : Real.exp x ≤ B := by
    exact Real.exp_bound' (by norm_num [x]) (by norm_num [x]) (n := 6) (by norm_num)
  have hnum : B ^ 2 < (1231 / 250 : ℝ) := by
    norm_num [B, S, x, Finset.sum_range_succ, Nat.factorial]
  calc
    Real.exp (797 / 500) = Real.exp x ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num [x]
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.exp_pos x).le hB 2
    _ < (1231 / 250 : ℝ) := hnum

/-- The positive stationary root lies in the certified rational interval. -/
private theorem leadingOnes_stationaryRoot_rational_bounds
    (c : ℝ) (hc1 : 1 < c) (hroot : (2 - c) * Real.exp c = 2) :
    (1593 / 1000 : ℝ) < c ∧ c < (797 / 500 : ℝ) := by
  have hleft : (2 : ℝ) < (2 - 1593 / 1000) * Real.exp (1593 / 1000) := by
    calc
      (2 : ℝ) < (2 - 1593 / 1000) * (1229 / 250) := by norm_num
      _ < (2 - 1593 / 1000) * Real.exp (1593 / 1000) :=
        mul_lt_mul_of_pos_left leadingOnes_exp_lower_rootEndpoint (by norm_num)
  have hright : (2 - 797 / 500) * Real.exp (797 / 500) < (2 : ℝ) := by
    calc
      (2 - 797 / 500) * Real.exp (797 / 500) < (2 - 797 / 500) * (1231 / 250) :=
        mul_lt_mul_of_pos_left leadingOnes_exp_upper_rootEndpoint (by norm_num)
      _ < (2 : ℝ) := by norm_num
  have hanti := proposed_leadingOnes_stationaryFactor_strictAntiOn.antitoneOn
  constructor
  · by_contra hnot
    have hle := hanti (show c ∈ Set.Ioi (1 : ℝ) from hc1)
      (by norm_num : (1593 / 1000 : ℝ) ∈ Set.Ioi 1) (le_of_not_gt hnot)
    dsimp only at hle
    rw [hroot] at hle
    linarith only [hle, hleft]
  · by_contra hnot
    have hle := hanti (by norm_num : (797 / 500 : ℝ) ∈ Set.Ioi 1)
      (show c ∈ Set.Ioi (1 : ℝ) from hc1) (le_of_not_gt hnot)
    dsimp only at hle
    rw [hroot] at hle
    linarith only [hle, hright]

/-- At the genuine stationary root, its exact equation bounds the fixed-rate
coefficient by rational interval arithmetic. -/
private theorem leadingOnes_stationaryCoefficient_rational_bounds
    (c : ℝ) (hc1 : 1 < c) (hroot : (2 - c) * Real.exp c = 2) :
    (771 / 1000 : ℝ) < leadingOnesFixedRateCoefficient c ∧
      leadingOnesFixedRateCoefficient c < (773 / 1000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := leadingOnes_stationaryRoot_rational_bounds c hc1 hroot
  have hc0 : 0 < c := lt_trans (by norm_num : (0 : ℝ) < 1) hc1
  have hc2 : c < 2 := lt_trans hhi (by norm_num)
  have hcne : c ≠ 0 := hc0.ne'
  have htwo : 2 - c ≠ 0 := (sub_pos.mpr hc2).ne'
  have hexp : Real.exp c = 2 / (2 - c) := by
    apply (eq_div_iff htwo).2
    nlinarith only [hroot]
  have hformula : leadingOnesFixedRateCoefficient c = 1 / (2 * c * (2 - c)) := by
    unfold leadingOnesFixedRateCoefficient
    rw [hexp]
    field_simp [hcne, htwo]
    ring
  have hden : 0 < 2 * c * (2 - c) := by positivity
  have hdenUpper : 2 * c * (2 - c) <
      2 * (1593 / 1000 : ℝ) * (2 - 1593 / 1000) := by
    have hprod : 0 < (c - 1593 / 1000) * (c + 1593 / 1000 - 2) :=
      mul_pos (sub_pos.mpr hlo) (by linarith only [hc1])
    nlinarith only [hprod]
  have hdenLower : 2 * (797 / 500 : ℝ) * (2 - 797 / 500) < 2 * c * (2 - c) := by
    have hprod : 0 < (797 / 500 - c) * (797 / 500 + c - 2) :=
      mul_pos (sub_pos.mpr hhi) (by linarith only [hc1])
    nlinarith only [hprod]
  rw [hformula]
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith only [hdenUpper]
  · apply (div_lt_iff₀ hden).2
    nlinarith only [hdenLower]

/-- Certified rational bounds and nearest-hundredth rounding for the actual
adaptive LeadingOnes runtime coefficient. -/
theorem leadingOnesAdaptive_optimalCoefficient_numerical_enclosure :
    (6795 / 10000 : ℝ) < Real.exp 1 / 4 ∧
      Real.exp 1 / 4 < (6796 / 10000 : ℝ) ∧
      round (100 * (Real.exp 1 / 4)) = (68 : ℤ) := by
  have hlo : (6795 / 10000 : ℝ) < Real.exp 1 / 4 := by
    nlinarith only [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 / 4 < (6796 / 10000 : ℝ) := by
    nlinarith only [Real.exp_one_lt_d9]
  refine ⟨hlo, hhi, ?_⟩
  rw [round_eq]
  apply Int.floor_eq_iff.mpr
  constructor <;> nlinarith only [hlo, hhi]

/-- A genuine global fixed-scale minimizer lies between `1.593` and `1.594`,
with coefficient between `0.771` and `0.773`. Their nearest-hundredth values
are respectively `1.59` and `0.77`. -/
theorem leadingOnes_fixedRate_optimum_numerical_enclosure :
    ∃ c : ℝ, (1593 / 1000 : ℝ) < c ∧ c < (797 / 500 : ℝ) ∧
      (2 - c) * Real.exp c = 2 ∧
      (∀ d : ℝ, 0 < d →
        leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) ∧
      (771 / 1000 : ℝ) < leadingOnesFixedRateCoefficient c ∧
      leadingOnesFixedRateCoefficient c < (773 / 1000 : ℝ) ∧
      round (100 * c) = (159 : ℤ) ∧
      round (100 * leadingOnesFixedRateCoefficient c) = (77 : ℤ) := by
  obtain ⟨c, hc1, _hc2, hroot, hmin, _hunique⟩ := leadingOnes_fixedRate_unique_optimum
  obtain ⟨hlo, hhi⟩ := leadingOnes_stationaryRoot_rational_bounds c hc1 hroot
  obtain ⟨hFlo, hFhi⟩ := leadingOnes_stationaryCoefficient_rational_bounds c hc1 hroot
  have hroundRate : round (100 * c) = (159 : ℤ) := by
    rw [round_eq]
    apply Int.floor_eq_iff.mpr
    constructor <;> nlinarith only [hlo, hhi]
  have hroundCoefficient : round (100 * leadingOnesFixedRateCoefficient c) = (77 : ℤ) := by
    rw [round_eq]
    apply Int.floor_eq_iff.mpr
    constructor <;> nlinarith only [hFlo, hFhi]
  exact ⟨c, hlo, hhi, hroot, hmin, hFlo, hFhi, hroundRate, hroundCoefficient⟩

/-- The asymptotic relative reduction from standard scale to a genuine optimal
fixed scale is strictly between ten and eleven percent. This compares the
certified coefficients, rather than asserting a finite-dimensional percentage. -/
theorem leadingOnes_fixedRate_optimum_relativeImprovement_bounds :
    ∃ c : ℝ, 0 < c ∧ (2 - c) * Real.exp c = 2 ∧
      (∀ d : ℝ, 0 < d →
        leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) ∧
      (1 / 10 : ℝ) <
        (leadingOnesFixedRateCoefficient 1 - leadingOnesFixedRateCoefficient c) /
          leadingOnesFixedRateCoefficient 1 ∧
      (leadingOnesFixedRateCoefficient 1 - leadingOnesFixedRateCoefficient c) /
          leadingOnesFixedRateCoefficient 1 < (11 / 100 : ℝ) := by
  obtain ⟨c, hcLo, _hcHi, hroot, hmin, hcFlo, hcFhi, _hroundRate,
    _hroundCoefficient⟩ := leadingOnes_fixedRate_optimum_numerical_enclosure
  have hc : 0 < c := lt_trans (by norm_num : (0 : ℝ) < 1593 / 1000) hcLo
  have hstandard : leadingOnesFixedRateCoefficient 1 = (Real.exp 1 - 1) / 2 := by
    norm_num [leadingOnesFixedRateCoefficient]
  have hstandardLo : (859 / 1000 : ℝ) < leadingOnesFixedRateCoefficient 1 := by
    rw [hstandard]
    nlinarith only [Real.exp_one_gt_d9]
  have hstandardHi : leadingOnesFixedRateCoefficient 1 < (43 / 50 : ℝ) := by
    rw [hstandard]
    nlinarith only [Real.exp_one_lt_d9]
  have hstandardPos : 0 < leadingOnesFixedRateCoefficient 1 :=
    lt_trans (by norm_num : (0 : ℝ) < 859 / 1000) hstandardLo
  refine ⟨c, hc, hroot, hmin, ?_, ?_⟩
  · apply (lt_div_iff₀ hstandardPos).2
    linarith only [hstandardLo, hcFhi]
  · apply (div_lt_iff₀ hstandardPos).2
    linarith only [hstandardHi, hcFlo]

/-- Euler's two inequalities bound each exact optimal residence term. -/
private theorem adaptiveOptimalResidenceTerm_bounds (i : ℕ) :
    Real.exp 1 * (i : ℝ) ≤ adaptiveOptimalResidenceTerm i ∧
      adaptiveOptimalResidenceTerm i ≤ Real.exp 1 * ((i : ℝ) + 1) := by
  have hupper : adaptiveOptimalResidenceTerm i ≤ Real.exp 1 * ((i : ℝ) + 1) := by
    have h := Real.one_add_inv_pow_le_exp (n := i)
    rw [← one_div, ← adaptiveOptimalResidenceTerm_ratio] at h
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)).1 h
  refine ⟨?_, hupper⟩
  by_cases hi : i = 0
  · simp [hi, adaptiveOptimalResidenceTerm]
  have hiR : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hx : 0 < 1 + 1 / (i : ℝ) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hid : ((i : ℝ) + 1) * (1 - (1 + 1 / (i : ℝ))⁻¹) = 1 := by
    field_simp
    ring
  have hl : 1 ≤ ((i : ℝ) + 1) * Real.log (1 + 1 / (i : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (i : ℝ) + 1)]
  have he : Real.exp 1 ≤ (1 + 1 / (i : ℝ)) ^ (i + 1) := by
    have h := Real.exp_le_exp.mpr hl
    simpa only [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log hx] using h
  have hid2 : adaptiveOptimalResidenceTerm i =
      (i : ℝ) * (1 + 1 / (i : ℝ)) ^ (i + 1) := by
    have hb : 1 + 1 / (i : ℝ) = ((i : ℝ) + 1) / (i : ℝ) := by field_simp
    rw [hb, div_pow]
    unfold adaptiveOptimalResidenceTerm
    push_cast
    rw [pow_succ (i : ℝ)]
    field_simp
  rw [hid2]
  nlinarith [mul_le_mul_of_nonneg_left he hiR.le]

/-- The finite adaptive enclosure announced on printed page 2 of P01,
for the verified reciprocal-score-plus-one schedule, measured in iterations.
The source body's schedule indexing remains a separate correspondence task. -/
theorem leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds
    (n : ℕ) [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)] :
    ENNReal.ofReal (Real.exp 1 * ((n : ℝ) ^ 2 - (n : ℝ)) / 4) ≤
      ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
            (leadingOnesTarget n) x) ∧
      ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n,
          runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
            (leadingOnesTarget n) x) ≤
        ENNReal.ofReal (Real.exp 1 * ((n : ℝ) ^ 2 + (n : ℝ)) / 4) := by
  classical
  rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum n]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) *
    ∑ i : Fin n, adaptiveOptimalResidenceTerm i.val) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin n, adaptiveOptimalResidenceTerm i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  have htri := adaptiveLinearWeightSum_eq n
  have hsum : (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Finset.sum_add_distrib] at htri
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at htri
    linarith
  have hlo := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (adaptiveOptimalResidenceTerm_bounds i).1)
  have hhi := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (adaptiveOptimalResidenceTerm_bounds i).2)
  rw [← Finset.mul_sum, hsum] at hlo
  rw [← Finset.mul_sum, htri] at hhi
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> nlinarith

/-- The preview's further adaptive improvement rounds to twelve percent
against a genuine globally optimal fixed-scale leading coefficient. -/
theorem leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve :
    ∃ c : ℝ, 0 < c ∧
      (∀ d : ℝ, 0 < d → leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) ∧
      round (100 * ((leadingOnesFixedRateCoefficient c - Real.exp 1 / 4) /
        leadingOnesFixedRateCoefficient c)) = (12 : ℤ) := by
  obtain ⟨c, hcLo, _hcHi, _hroot, hmin, hFlo, hFhi, _hrate, _hcoef⟩ :=
    leadingOnes_fixedRate_optimum_numerical_enclosure
  obtain ⟨haLo, haHi, _⟩ := leadingOnesAdaptive_optimalCoefficient_numerical_enclosure
  have hc : 0 < c := lt_trans (by norm_num : (0 : ℝ) < 1593 / 1000) hcLo
  have hFpos : 0 < leadingOnesFixedRateCoefficient c :=
    lt_trans (by norm_num : (0 : ℝ) < 771 / 1000) hFlo
  have hlo : (23 / 200 : ℝ) <
      (leadingOnesFixedRateCoefficient c - Real.exp 1 / 4) /
        leadingOnesFixedRateCoefficient c := by
    apply (lt_div_iff₀ hFpos).2
    nlinarith only [hFlo, haHi]
  have hhi : (leadingOnesFixedRateCoefficient c - Real.exp 1 / 4) /
      leadingOnesFixedRateCoefficient c < (1 / 8 : ℝ) := by
    apply (div_lt_iff₀ hFpos).2
    nlinarith only [hFhi, haLo]
  refine ⟨c, hc, hmin, ?_⟩
  rw [round_eq]
  apply Int.floor_eq_iff.mpr
  constructor <;> nlinarith only [hlo, hhi]

end ECRuntime
