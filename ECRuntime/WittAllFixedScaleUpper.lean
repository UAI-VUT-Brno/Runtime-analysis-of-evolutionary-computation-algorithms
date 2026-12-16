import ECRuntime.IndependentBitFactorialMoment
import ECRuntime.StaticUnaryUnbiasedSharpMomentUpper
import ECRuntime.WittMutationExtendedRateAsymptotics
import Mathlib

open Filter
namespace ECRuntime

/-! P10, journal upper-bound corollaries. The original positive sorted-weight
expectation result is retained. Exact adaptive source thresholds give sharp
fixed-scale expectation/probability bounds and polynomial bounds under the
source inverse-polynomial and logarithmic-rate envelopes for nonzero affine
objectives, uniformly over initial states. Matching lower bounds belong to
their separately verified history-policy chain. -/

/-- Every fixed positive mutation scale has the sharp upper runtime coefficient,
uniformly over initial states and positive nonincreasing linear weights. -/
theorem wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (w : Fin n → ℝ),
      PositiveLinearWeights w → NonincreasingLinearWeights w →
      ∀ x : BitString n,
      runtimeSup (onePlusOneTransition (scaledMutationRate c n) (linearFitness w))
        ({allOnes n} : Set (BitString n)) x ≤
      ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ)) := by
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (div_pos hε (by norm_num)) zero_lt_one
  have hδone : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  have hδsq : δ ^ 2 ≤ δ := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
  have hsmall : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith
  let a : ℝ := c * Real.exp (-c)
  let p₀ : ℝ := a / 2
  let L : ℝ := Real.exp c / c
  have ha : 0 < a := mul_pos hc (Real.exp_pos (-c))
  have hp₀ : 0 < p₀ := div_pos ha (by norm_num)
  have hp₀a : p₀ < a := by dsimp [p₀]; linarith
  have hL : 0 < L := div_pos (Real.exp_pos c) hc
  have hmassLimit : Tendsto
      (fun n : ℕ => (n : ℝ) * scaledLinearSingletonRate c n) atTop (nhds a) := by
    simpa only [a] using nat_mul_scaledLinearSingletonRate_tendsto_fixed c
  have hmassEvent : ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (n : ℝ) * scaledLinearSingletonRate c n :=
    (hmassLimit.eventually (Ioi_mem_nhds hp₀a)).mono (fun _ hn => hn.le)
  have hinvLimit : Tendsto
      (fun n : ℕ => ((n : ℝ) * scaledLinearSingletonRate c n)⁻¹) atTop (nhds L) := by
    simpa only [L, wittMutationLeadingRuntimeFactor] using
      normalized_inverse_scaledLinearSingletonRate_tendsto_leadingFactor_fixed hc
  have hLδ : L < (1 + δ) * L := by nlinarith
  have hinvEvent : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * scaledLinearSingletonRate c n)⁻¹ ≤ (1 + δ) * L :=
    (hinvLimit.eventually (Iio_mem_nhds hLδ)).mono (fun _ hn => hn.le)
  obtain ⟨N, hN⟩ :=
    StaticUnaryUnbiasedMutation.correctedLinearPotential_runtimeSup_le_sharpUpper_uniform_moments
      (p₀ := p₀) (C₁ := c) (C₂ := c ^ 2) (epsilon := δ)
      hp₀ hc.le (sq_nonneg c) hδ
  have hdim : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (Filter.eventually_gt_atTop c)
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop (2 : ℕ),
    hdim, hmassEvent, hinvEvent] with n hnN hn2 hcn hmass hinv
  intro w hw hmono x
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let p : ℝ := scaledMutationRate c n
  have hp0 : 0 ≤ p := scaledMutationRate_nonneg hc.le
  have hp1 : p ≤ 1 := (scaledMutationRate_lt_one hn hcn).le
  let law : StaticUnaryUnbiasedMutation n :=
    StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1
  have hmassEq : law.oneBitMass = (n : ℝ) * scaledLinearSingletonRate c n := by
    dsimp [law]
    rw [StaticUnaryUnbiasedMutation.independentBitLaw_oneBitMass]
    rfl
  have hmassLaw : p₀ ≤ law.oneBitMass := by rw [hmassEq]; exact hmass
  have hmeanEq : law.meanRadius = c := by
    change (StaticUnaryUnbiasedMutation.independentBitLaw (n := n) p hp0 hp1).meanRadius = c
    rw [proposed_independentBitLaw_meanRadius_eq_n_mul_p]
    dsimp [p]
    rw [scaledMutationRate_eq_div_of_pos hn]
    field_simp [ne_of_gt hnR]
  have hpred : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sub_le n 1)
  have hsecond : law.secondFactorialRadiusMoment ≤ c ^ 2 := by
    calc
      law.secondFactorialRadiusMoment = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p ^ 2 :=
        StaticUnaryUnbiasedMutation.independentBitLaw_secondFactorialRadiusMoment n p hp0 hp1
      _ = c ^ 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
        dsimp [p]
        rw [scaledMutationRate_eq_div_of_pos hn]
        field_simp [ne_of_gt hnR]
      _ ≤ c ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hnR).2 hpred) (sq_nonneg c)
      _ = c ^ 2 := mul_one _
  have hbase := hN n hnN law hmassLaw hmeanEq.le hsecond w hw hmono x
  have htransition : law.transition (linearFitness w) =
      onePlusOneTransition p (linearFitness w) :=
    StaticUnaryUnbiasedMutation.independentBitLaw_transition_eq_onePlusOneTransition p hp0 hp1 _
  rw [htransition] at hbase
  have hinvLaw : law.oneBitMass⁻¹ ≤ (1 + δ) * L := by rw [hmassEq]; exact hinv
  let A : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n by omega)
  have hA : 0 ≤ A := mul_nonneg hnR.le hlog
  have hprefix : 0 ≤ (1 + δ) * A := mul_nonneg (by linarith) hA
  have hbound : (1 + δ) * ((n : ℝ) * Real.log (n : ℝ) / law.oneBitMass) ≤
      (1 + ε) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ) := by
    calc
      (1 + δ) * ((n : ℝ) * Real.log (n : ℝ) / law.oneBitMass) =
          ((1 + δ) * A) * law.oneBitMass⁻¹ := by dsimp [A]; ring
      _ ≤ ((1 + δ) * A) * ((1 + δ) * L) := mul_le_mul_of_nonneg_left hinvLaw hprefix
      _ = (1 + δ) ^ 2 * (L * A) := by ring
      _ ≤ (1 + ε) * (L * A) := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hL.le hA)
      _ = (1 + ε) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ) := by dsimp [L, A]; ring
  exact hbase.trans (ENNReal.ofReal_le_ofReal hbound)


open scoped Classical


private theorem sqrtLog_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds (0 : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA := Real.tendsto_sqrt_atTop.comp hlog
  have hinv := tendsto_inv_atTop_zero.comp hA
  apply hinv.congr'
  filter_upwards [hlog.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  have hAp : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hn
  have he : Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
      1 / Real.sqrt (Real.log (n : ℝ)) := by
    apply (div_eq_div_iff hn.ne' hAp.ne').2
    simpa only [one_mul, pow_two] using Real.sq_sqrt hn.le
  simpa only [one_div, Function.comp_apply] using he.symm

private theorem sqrtLog_slack_ratio_tendsto_one :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ)) /
      (Real.sqrt (Real.log (n : ℝ)) - 1)) atTop (nhds (1 : ℝ)) := by
  let A : ℕ → ℝ := fun n => Real.sqrt (Real.log (n : ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto A atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hAm : Tendsto (fun n => A n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hA.eventually (eventually_ge_atTop (b + 1))] with n hn
    linarith only [hn]
  have hi := tendsto_inv_atTop_zero.comp hAm
  have hh : Tendsto (fun n => 1 + (A n - 1)⁻¹) atTop (nhds (1 : ℝ)) := by
    simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add hi
  apply hh.congr'
  filter_upwards [hA.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
  change 1 + (A n - 1)⁻¹ = A n / (A n - 1)
  field_simp [(sub_pos.mpr hn).ne']
  ring

private noncomputable def fixedScaleSharpThreshold (c : ℝ) (n : ℕ) : ℝ :=
  let p := scaledMutationRate c n
  let a := Real.sqrt (Real.log (n : ℝ))
  let s := (1 - p) ^ (n - 1)
  s⁻¹ * ((n : ℝ) * a ^ 2 * s⁻¹ / (a - 1) +
    a * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + a) / ((a - 1) * p))

private theorem fixedScaleSharpThreshold_normalized_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => fixedScaleSharpThreshold c n / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds (Real.exp c / c)) := by
  let s : ℕ → ℝ := fun n => (1 - scaledMutationRate c n) ^ (n - 1)
  let a : ℕ → ℝ := fun n => Real.sqrt (Real.log (n : ℝ))
  let L : ℕ → ℝ := fun n => Real.log (n : ℝ)
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hs : Tendsto s atTop (nhds (Real.exp (-c))) :=
    scaledMutation_survival_pow_pred_tendsto_exp_neg_fixed c
  have hsInv := hs.inv₀ (Real.exp_ne_zero (-c))
  have hslog : Tendsto (fun n => Real.log (s n)) atTop (nhds (-c)) := by
    simpa only [Real.log_exp] using hs.log (Real.exp_ne_zero (-c))
  have hli : Tendsto (fun n => (L n)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hlog
  have hsmall : Tendsto (fun n => (Real.log (s n) - Real.log c) / L n) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero, div_eq_mul_inv] using (hslog.sub_const (Real.log c)).mul hli
  have har : Tendsto (fun n => a n / L n) atTop (nhds (0 : ℝ)) := sqrtLog_ratio_tendsto_zero
  have hlast : Tendsto (fun n => c * (a n / L n) / s n) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero, zero_div, Pi.div_def] using (har.const_mul c).div hs (Real.exp_ne_zero (-c))
  have hbracket : Tendsto (fun n => 1 + (Real.log (s n) - Real.log c) / L n +
      a n / L n + c * (a n / L n) / s n) atTop (nhds (1 : ℝ)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add hsmall).add har).add hlast
  have hK : Tendsto (fun n => (c * s n)⁻¹) atTop (nhds (Real.exp c / c)) := by
    have h := (hs.const_mul c).inv₀ (mul_ne_zero hc.ne' (Real.exp_ne_zero (-c)))
    convert h using 1
    rw [Real.exp_neg]
    field_simp
  have htotal : Tendsto (fun n => a n / (a n - 1) * (c * s n)⁻¹ *
      (1 + (Real.log (s n) - Real.log c) / L n + a n / L n + c * (a n / L n) / s n))
      atTop (nhds (Real.exp c / c)) := by
    simpa only [one_mul, mul_one] using (sqrtLog_slack_ratio_tendsto_one.mul hK).mul hbracket
  apply htotal.congr'
  have hdim : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hdim,
    hlog.eventually (eventually_gt_atTop (0 : ℝ)), hA.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn hcn hLn han
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 < scaledMutationRate c n := by
    rw [scaledMutationRate_eq_div_of_pos hn0]; exact div_pos hc hnR
  have hp1 : scaledMutationRate c n < 1 := scaledMutationRate_lt_one hn0 hcn
  have hq : 0 < 1 - scaledMutationRate c n := sub_pos.mpr hp1
  have hsn : 0 < s n := pow_pos hq _
  have hAm : a n - 1 ≠ 0 := (sub_pos.mpr han).ne'
  have hpowlog : ((n - 1 : ℕ) : ℝ) * Real.log (1 - scaledMutationRate c n) = Real.log (s n) := by
    exact (Real.log_pow _ _).symm
  have hplog : Real.log (1 / scaledMutationRate c n) = L n - Real.log c := by
    rw [scaledMutationRate_eq_div_of_pos hn0]
    have he : (1 : ℝ) / (c / (n : ℝ)) = (n : ℝ) / c := by field_simp
    rw [he, Real.log_div hnR.ne' hc.ne']
  change _ = fixedScaleSharpThreshold c n / ((n : ℝ) * L n)
  dsimp only [fixedScaleSharpThreshold]
  rw [hpowlog, hplog]
  change a n / (a n - 1) * (c * s n)⁻¹ *
      (1 + (Real.log (s n) - Real.log c) / L n + a n / L n + c * (a n / L n) / s n) =
    (s n)⁻¹ * ((n : ℝ) * (a n) ^ 2 * (s n)⁻¹ / (a n - 1) +
      a n * (L n - Real.log c + Real.log (s n) + a n) / ((a n - 1) * scaledMutationRate c n)) /
        ((n : ℝ) * L n)
  rw [scaledMutationRate_eq_div_of_pos hn0]
  field_simp [hc.ne', hnR.ne', hsn.ne', hLn.ne', hAm]
  ring

/-- Sharp fixed-scale high-probability source upper bound for actual nonzero-affine objectives.
The eventual cutoff is uniform over coefficients, offsets and starting states. -/
theorem onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper
    {c ε η : ℝ} (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (hp0 : 0 < scaledMutationRate c n) (hp1 : scaledMutationRate c n < 1),
      ∀ (w : Fin n → ℝ), (∀ i, w i ≠ 0) → ∀ (offset : ℝ) (x : BitString n),
      runtimeTailMass
        (transitionTrajectoryMeasure
          (onePlusOneTransition (scaledMutationRate c n) (fun z => linearFitness w z + offset))
          (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + offset)) x)
        (transitionTrajectoryFirstHittingTime
          (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x)
        (ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ))) ≤
          ENNReal.ofReal η := by
  classical
  let a : ℕ → ℝ := fun n => Real.sqrt (Real.log (n : ℝ))
  let K := Real.exp c / c
  have hK : 0 < K := div_pos (Real.exp_pos c) hc
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hfail : Tendsto (fun n => Real.exp (-a n)) atTop (nhds (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hA
  have hthreshold : ∀ᶠ n : ℕ in atTop,
      fixedScaleSharpThreshold c n / ((n : ℝ) * Real.log (n : ℝ)) < (1 + ε) * K :=
    (fixedScaleSharpThreshold_normalized_tendsto hc).eventually
      (Iio_mem_nhds (by dsimp [K]; nlinarith))
  have hfailure : ∀ᶠ n : ℕ in atTop, Real.exp (-a n) < η :=
    hfail.eventually (Iio_mem_nhds hη)
  have hdim : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hdim, hthreshold, hfailure,
    hA.eventually (eventually_gt_atTop (1 : ℝ))] with n hn hcn hth hfa han
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 < scaledMutationRate c n := by
    rw [scaledMutationRate_eq_div_of_pos hn0]; exact div_pos hc hnR
  have hp1 : scaledMutationRate c n < 1 := scaledMutationRate_lt_one hn0 hcn
  refine ⟨hp0, hp1, ?_⟩
  intro w hw offset x
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb : fixedScaleSharpThreshold c n ≤ (1 + ε) * K * (n : ℝ) * Real.log (n : ℝ) := by
    have h := (div_lt_iff₀ (mul_pos hnR hL)).mp hth
    nlinarith only [h]
  have hsource := onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br hn0 hp0 hp1 han
    w hw offset x (a n) (by linarith)
  change runtimeTailMass _ _ (ENNReal.ofReal (fixedScaleSharpThreshold c n)) ≤ _ at hsource
  apply le_trans ?_ (hsource.trans (ENNReal.ofReal_le_ofReal hfa.le))
  apply MeasureTheory.measure_mono
  intro path hpath
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb) hpath


/-- Sharp fixed-scale source expectation upper bound for actual nonzero-affine objectives,
uniform over coefficients, offsets and initial states for every fixed positive rate scale. -/
theorem onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Fin n → ℝ),
      (∀ i, w i ≠ 0) → ∀ (offset : ℝ) (x : BitString n),
      runtimeSup (onePlusOneTransition (scaledMutationRate c n) (fun z => linearFitness w z + offset))
        (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x ≤
      ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * (n : ℝ) * Real.log (n : ℝ)) := by
  classical
  let a : ℕ → ℝ := fun n => Real.sqrt (Real.log (n : ℝ))
  let K := Real.exp c / c
  have hK : 0 < K := div_pos (Real.exp_pos c) hc
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hthreshold : ∀ᶠ n : ℕ in atTop,
      fixedScaleSharpThreshold c n / ((n : ℝ) * Real.log (n : ℝ)) < (1 + ε) * K :=
    (fixedScaleSharpThreshold_normalized_tendsto hc).eventually
      (Iio_mem_nhds (by dsimp [K]; nlinarith))
  have hdim : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hdim, hthreshold,
    hA.eventually (eventually_gt_atTop (1 : ℝ))] with n hn hcn hth han
  intro w hw offset x
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 < scaledMutationRate c n := by
    rw [scaledMutationRate_eq_div_of_pos hn0]; exact div_pos hc hnR
  have hp1 : scaledMutationRate c n < 1 := scaledMutationRate_lt_one hn0 hcn
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb : fixedScaleSharpThreshold c n ≤ (1 + ε) * K * (n : ℝ) * Real.log (n : ℝ) := by
    have h := (div_lt_iff₀ (mul_pos hnR hL)).mp hth
    nlinarith only [h]
  let p := scaledMutationRate c n
  let s := (1 - p) ^ (n - 1)
  let b1 := s⁻¹ * ((n : ℝ) * (a n) ^ 2 * s⁻¹ / (a n - 1) +
    a n * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + 1) / ((a n - 1) * p))
  have hsn : 0 < s := pow_pos (sub_pos.mpr hp1) _
  have hb1 : b1 ≤ fixedScaleSharpThreshold c n := by
    change s⁻¹ * ((n : ℝ) * (a n) ^ 2 * s⁻¹ / (a n - 1) +
      a n * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + 1) / ((a n - 1) * p)) ≤
      s⁻¹ * ((n : ℝ) * (a n) ^ 2 * s⁻¹ / (a n - 1) +
      a n * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + a n) / ((a n - 1) * p))
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsn.le)
    apply (add_le_add_iff_left _).2
    apply div_le_div_of_nonneg_right _ (mul_nonneg (sub_pos.mpr han).le hp0.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsource := onePlusOne_nonzeroAffine_runtimeSup_le_source_b1 hn0 hp0 hp1 han w hw offset x
  change runtimeSup _ _ x ≤ ENNReal.ofReal b1 at hsource
  exact hsource.trans (ENNReal.ofReal_le_ofReal (hb1.trans hb))


private theorem polynomial_survival_inverse_le (A n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1/2)
    (hpUpper : p ≤ (A : ℝ) * Real.log (n : ℝ) / (n : ℝ)) :
    ((1-p) ^ (n-1))⁻¹ ≤ (n : ℝ) ^ (2*A) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1-p := by linarith
  have hs : 0 < (1-p)^(n-1) := pow_pos hq _
  have hN : 0 < (n : ℝ)^(2*A) := pow_pos hnR _
  have hi : (1-p)⁻¹ ≤ 1+2*p := by
    rw [← one_div]
    apply (div_le_iff₀ hq).2
    have h := mul_nonneg hp0 (show 0 ≤ 1-2*p by linarith)
    nlinarith
  have hlogq : -(2*p) ≤ Real.log (1-p) := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    linarith
  have hlow : ((n : ℝ)^(2*A))⁻¹ ≤ (1-p)^(n-1) := by
    apply (Real.log_le_log_iff (inv_pos.mpr hN) hs).mp
    rw [Real.log_inv, Real.log_pow, Real.log_pow]
    have hpN : p*(n : ℝ) ≤ (A : ℝ)*Real.log (n : ℝ) := (le_div_iff₀ hnR).mp hpUpper
    have hpred : ((n-1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hmul := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg (n-1) : (0 : ℝ) ≤ ((n-1 : ℕ) : ℝ))
    have hpn := mul_le_mul_of_nonneg_right hpred hp0
    push_cast
    nlinarith only [hpN, hmul, hpn]
  have hmul := (div_le_iff₀ hN).mp (show (1 : ℝ)/(n : ℝ)^(2*A) ≤ (1-p)^(n-1) by simpa only [one_div] using hlow)
  rw [← one_div]
  apply (div_le_iff₀ hs).2
  nlinarith only [hmul]

private noncomputable def polynomial_source_b (n : ℕ) (p r : ℝ) : ℝ :=
  let s := (1-p)^(n-1)
  s⁻¹ * (4*(n : ℝ)*s⁻¹ + 2*(Real.log (1/p) + ((n-1 : ℕ) : ℝ)*Real.log (1-p) + r)/p)

private theorem polynomial_source_b_le (A B n : ℕ) (hn : 4 ≤ n) (hnB : 2*(B+1) ≤ n)
    (p r : ℝ) (hpLower : ((n : ℝ)^B)⁻¹ ≤ p) (hpHalf : p ≤ 1/2)
    (hpUpper : p ≤ (A : ℝ)*Real.log (n : ℝ)/(n : ℝ)) (hr : r ≤ Real.log (n : ℝ)) :
    polynomial_source_b n p r ≤ (n : ℝ)^(4*A+2*B+4) := by
  let N : ℝ := n
  let s := (1-p)^(n-1)
  let E := 4*A+2*B+4
  have hnR : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast (show 2 ≤ n by omega)
  have hN4 : 4 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hcoef : (2 : ℝ)*((B : ℝ)+1) ≤ N := by dsimp only [N]; exact_mod_cast hnB
  have hNB : 0 < N^B := pow_pos hnR _
  have hp0 : 0 < p := lt_of_lt_of_le (inv_pos.mpr hNB) hpLower
  have hq : 0 < 1-p := by linarith only [hpHalf]
  have hs : 0 < s := pow_pos hq _
  have hIs : s⁻¹ ≤ N^(2*A) := polynomial_survival_inverse_le A n (by omega) p hp0.le hpHalf hpUpper
  have hIp : p⁻¹ ≤ N^B := by
    have hh := (div_le_iff₀ hNB).mp (show (1 : ℝ)/N^B ≤ p by simpa only [one_div] using hpLower)
    rw [← one_div]
    exact (div_le_iff₀ hp0).2 (by nlinarith only [hh])
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN : Real.log N ≤ N := Real.log_le_self hnR.le
  have hlogP : Real.log (1/p) ≤ (B : ℝ)*Real.log N := by
    calc
      Real.log (1/p) ≤ Real.log (N^B) := Real.log_le_log (div_pos zero_lt_one hp0) (by simpa only [one_div] using hIp)
      _ = _ := Real.log_pow _ _
  have hlogq : Real.log (1-p) ≤ 0 := Real.log_nonpos hq.le (by linarith only [hp0])
  have hdrop : ((n-1 : ℕ) : ℝ)*Real.log (1-p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlogq
  have hnum : Real.log (1/p) + ((n-1 : ℕ) : ℝ)*Real.log (1-p) + r ≤ ((B : ℝ)+1)*Real.log N := by
    nlinarith only [hlogP, hdrop, hr]
  have hmain : polynomial_source_b n p r ≤
      4*N*(s⁻¹)^2 + 2*((B : ℝ)+1)*Real.log N*p⁻¹*s⁻¹ := by
    change s⁻¹*(4*N*s⁻¹ + 2*(Real.log (1/p) + ((n-1 : ℕ) : ℝ)*Real.log (1-p) + r)/p) ≤ _
    calc
      _ ≤ s⁻¹*(4*N*s⁻¹ + 2*(((B : ℝ)+1)*Real.log N)/p) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
        apply (add_le_add_iff_left _).2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) hp0.le
      _ = _ := by ring
  have heq : (N^(2*A))^2 = N^(4*A) := by
    rw [← pow_mul]
    congr 1
    omega
  have hfirst : 4*N*(s⁻¹)^2 ≤ N^(4*A+2) := by
    calc
      _ ≤ 4*N*(N^(2*A))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hIs 2) (by positivity)
      _ = 4*N^(4*A+1) := by rw [heq, pow_succ]; ring
      _ ≤ N*N^(4*A+1) := mul_le_mul_of_nonneg_right hN4 (pow_nonneg hnR.le _)
      _ = _ := by rw [show 4*A+2 = (4*A+1)+1 by omega, pow_succ]; ring
  have hsecond : 2*((B : ℝ)+1)*Real.log N*p⁻¹*s⁻¹ ≤ N^(2*A+B+2) := by
    calc
      _ ≤ 2*((B : ℝ)+1)*N*N^B*N^(2*A) := by
        gcongr
      _ ≤ N*N*N^B*N^(2*A) := by gcongr
      _ = _ := by
        rw [show 2*A+B+2 = 2+B+2*A by omega, pow_add, pow_add, pow_two]
  have hpow1 : N^(4*A+2) ≤ N^(E-1) := pow_le_pow_right₀ hN1 (by dsimp [E]; omega)
  have hpow2 : N^(2*A+B+2) ≤ N^(E-1) := pow_le_pow_right₀ hN1 (by dsimp [E]; omega)
  have hlast : 2*N^(E-1) ≤ N^E := by
    calc
      _ ≤ N*N^(E-1) := mul_le_mul_of_nonneg_right hN2 (pow_nonneg hnR.le _)
      _ = N^(E-1)*N := mul_comm _ _
      _ = N^((E-1)+1) := (pow_succ N (E-1)).symm
      _ = N^E := by rfl
  exact hmain.trans (by nlinarith only [hfirst, hsecond, hpow1, hpow2, hlast])


open Asymptotics

private theorem polynomial_rate_envelopes
    (p : ℕ → ℝ) (C K : ℝ) (hK : 0 < K)
    (hUpper : p =O[atTop] (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)))
    (hLower : ∀ᶠ n : ℕ in atTop, K*(n : ℝ)^(-C) ≤ p n) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)^B)⁻¹ ≤ p n ∧ p n ≤ (A : ℝ)*Real.log (n : ℝ)/(n : ℝ) := by
  obtain ⟨a, ha, hU⟩ := hUpper.exists_pos
  obtain ⟨A, hAa⟩ := exists_nat_gt a
  have hA : 0 < A := by exact_mod_cast (lt_trans ha hAa)
  obtain ⟨B, hBC0⟩ := exists_nat_gt (max C 0)
  have hBC : C < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hBC0
  have hB : 0 < B := by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hBC0)
  have hsmallLim : Tendsto (fun n : ℕ => (n : ℝ)^(-((B : ℝ)-C))) atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hBC)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-((B : ℝ)-C)) ≤ K :=
    (hsmallLim.eventually (Iio_mem_nhds hK)).mono (fun _ h => h.le)
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hU.bound, hsmall, hLower] with n hn hup hsm hlo
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  constructor
  · calc
      ((n : ℝ)^B)⁻¹ = (n : ℝ)^(-(B : ℝ)) := by rw [Real.rpow_neg hnR.le, Real.rpow_natCast]
      _ = (n : ℝ)^(-((B : ℝ)-C)+(-C)) := by congr 1; ring
      _ = (n : ℝ)^(-((B : ℝ)-C))*(n : ℝ)^(-C) := Real.rpow_add hnR _ _
      _ ≤ K*(n : ℝ)^(-C) := mul_le_mul_of_nonneg_right hsm (Real.rpow_nonneg hnR.le _)
      _ ≤ p n := hlo
  · have hbase : 0 ≤ Real.log (n : ℝ)/(n : ℝ) := div_nonneg (Real.log_nonneg hN1) hnR.le
    have hu : |p n| ≤ a*(Real.log (n : ℝ)/(n : ℝ)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hbase] using hup
    have hmul := mul_le_mul_of_nonneg_right hAa.le hbase
    have h := (le_abs_self (p n)).trans (hu.trans hmul)
    simpa only [mul_div_assoc] using h


private theorem polynomial_source_b_eq (n : ℕ) (p r : ℝ) :
    (let s : ℝ := (1-p)^(n-1);
      s⁻¹ * ((n : ℝ)*(2 : ℝ)^2*s⁻¹/((2 : ℝ)-1) +
      2*(Real.log (1/p) + ((n-1 : ℕ) : ℝ)*Real.log (1-p) + r)/(((2 : ℝ)-1)*p))) =
      polynomial_source_b n p r := by
  dsimp only [polynomial_source_b]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num, show (2 : ℝ)-1 = 1 by norm_num, div_one, one_mul]
  ring

/-- Polynomial actual mean and high-probability upper bounds under the source rate
envelopes, uniform over every nonzero-affine objective and starting state. -/
theorem onePlusOne_nonzeroAffine_polynomial_runtime_and_tail
    (p : ℕ → ℝ) (C K : ℝ) (hK : 0 < K)
    (hUpper : p =O[atTop] (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)))
    (hLower : ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ (-C) ≤ p n) :
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ (hp0 : 0 < p n) (hp1 : p n < 1),
      ∀ (w : Fin n → ℝ), (∀ i, w i ≠ 0) → ∀ (offset : ℝ) (x : BitString n),
      runtimeSup (onePlusOneTransition (p n) (fun z => linearFitness w z + offset))
        (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x ≤ ENNReal.ofReal ((n : ℝ)^e) ∧
      runtimeTailMass
        (transitionTrajectoryMeasure (onePlusOneTransition (p n) (fun z => linearFitness w z + offset))
          (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + offset)) x)
        (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x)
        (ENNReal.ofReal ((n : ℝ)^e)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
  classical
  obtain ⟨A, B, _hA, _hB, henv⟩ := polynomial_rate_envelopes p C K hK hUpper hLower
  have hLogDiv : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hscaled : Tendsto (fun n : ℕ => (A : ℝ)*Real.log (n : ℝ)/(n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero, mul_div_assoc] using hLogDiv.const_mul (A : ℝ)
  have hhalf : ∀ᶠ n : ℕ in atTop, (A : ℝ)*Real.log (n : ℝ)/(n : ℝ) < 1/2 :=
    hscaled.eventually (Iio_mem_nhds (by norm_num))
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨4*A+2*B+4, ?_⟩
  filter_upwards [henv, hhalf, eventually_ge_atTop (4 : ℕ),
    eventually_ge_atTop (2*(B+1)), hLog.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hen hnHalf hn hnB hlog
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 < p n := lt_of_lt_of_le (inv_pos.mpr (pow_pos hnR B)) hen.1
  have hpHalf : p n ≤ 1/2 := (hen.2.trans_lt hnHalf).le
  have hp1 : p n < 1 := by linarith only [hpHalf]
  refine ⟨hp0, hp1, ?_⟩
  intro w hw offset x
  have hm := onePlusOne_nonzeroAffine_runtimeSup_le_source_b1 hn0 hp0 hp1
    (by norm_num : (1 : ℝ) < 2) w hw offset x
  dsimp only at hm
  have hem := polynomial_source_b_eq n (p n) 1
  dsimp only at hem
  rw [hem] at hm
  have hmb := polynomial_source_b_le A B n hn hnB (p n) 1 hen.1 hpHalf hen.2 hlog
  have ht := onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br hn0 hp0 hp1
    (by norm_num : (1 : ℝ) < 2) w hw offset x (Real.log (n : ℝ))
    (lt_of_lt_of_le zero_lt_one hlog)
  dsimp only at ht
  have het := polynomial_source_b_eq n (p n) (Real.log (n : ℝ))
  dsimp only at het
  rw [het, Real.exp_neg, Real.exp_log hnR] at ht
  have htb := polynomial_source_b_le A B n hn hnB (p n) (Real.log (n : ℝ)) hen.1 hpHalf hen.2 le_rfl
  refine ⟨hm.trans (ENNReal.ofReal_le_ofReal hmb), ?_⟩
  apply le_trans ?_ ht
  apply MeasureTheory.measure_mono
  intro path hpath
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htb) hpath



private theorem nonzeroAffine_standard_data {n : ℕ} (hn : 4 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (offset : ℝ) :
    ∃ V : BitString n → ℝ, (∀ x, 0 ≤ V x) ∧
      realPotentialTarget V = finiteGlobalMaximizers (fun z => linearFitness w z + offset) ∧
      (∀ x, x ∉ realPotentialTarget V → 1 ≤ V x ∧ Real.log (V x) ≤ 1+Real.log (n : ℝ)) ∧
      HasMultiplicativeDriftLowerBound
        (onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset))
        V (wittStandardLinearDriftRate n) := by
  classical
  obtain ⟨e, a, haPos, haMono, hk, hmax⟩ := onePlusOne_affine_normalization w hw offset
  let Q := onePlusOneTransition (standardMutationRate n) (linearFitness a)
  let P := onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset)
  let V := wittStandardLinearPotential a
  let U : BitString n → ℝ := fun x => V (e x)
  have hzero (z : BitString n) : V z = 0 ↔ z = allOnes n := wittStandardLinearPotential_eq_zero_iff a z
  have ht : realPotentialTarget U = finiteGlobalMaximizers (fun z => linearFitness w z + offset) := by
    ext x
    change V (e x) = 0 ↔ x ∈ finiteGlobalMaximizers (fun z => linearFitness w z + offset)
    exact (hzero (e x)).trans (hmax x).symm
  have hdrop (x : BitString n) : driftAt P U x = driftAt Q V (e x) := by
    unfold driftAt expectedValueAfter
    change V (e x) - (∑ y, P x y * V (e y)) = V (e x) - (∑ y, Q (e x) y * V y)
    congr 1
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    exact congrArg (fun t : ℝ => t * V (e y)) (hk (standardMutationRate n) x y).symm
  have hinit (x : BitString n) (hx : x ∉ realPotentialTarget U) :
      1 ≤ U x ∧ Real.log (U x) ≤ 1+Real.log (n : ℝ) := by
    have hne : e x ≠ allOnes n := fun h => hx ((hzero (e x)).2 h)
    have hmin : 1 ≤ U x := one_le_wittStandardLinearPotential_of_ne_allOnes a (e x) hne
    have hupper : U x ≤ Real.exp 1*(n : ℝ) := by
      have h := wittStandardLinearPotential_le_en a (e x)
      change V (e x) ≤ _
      dsimp only [V] at *
      nlinarith only [h]
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hmin) hupper
    rw [wittStandard_log_en (by omega : 0 < n)] at hlog
    exact ⟨hmin,hlog⟩
  refine ⟨U, (fun x => wittStandardLinearPotential_nonneg a (e x)), ht, hinit, ?_⟩
  have hmult := wittStandard_hasMultiplicativeDriftLowerBound_sharp hn a haPos haMono
  intro x hx
  exact (hmult (e x) hx).trans_eq (hdrop x).symm

/-- Source T5.1 sharp standard-rate mean for the actual nonzero-affine algorithm. -/
theorem onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1
    {n : ℕ} (hn : 4 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0)
    (offset : ℝ) (x : BitString n) :
    runtimeSup (onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset))
      (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x ≤
      ENNReal.ofReal ((Real.exp 1 * (n : ℝ)) * (Real.log (n : ℝ) + 2)) := by
  classical
  let P := onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset)
  let d := wittStandardLinearDriftRate n
  let A := Real.exp 1*(n : ℝ)
  have hp := standardMutationRate_mem_unitInterval_linear (by omega : 2 ≤ n)
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp.1 hp.2 _
  have hd : 0 < d := wittStandardLinearDriftRate_pos (by omega)
  have hA : 0 < A := mul_pos (Real.exp_pos 1) (by exact_mod_cast (show 0 < n by omega))
  obtain ⟨V,hV,ht,hinit,hmult⟩ := nonzeroAffine_standard_data hn w hw offset
  have hmin : ∀ z, z ∉ realPotentialTarget V → 1 ≤ V z := fun z hz => (hinit z hz).1
  have hbound := multiplicativeDrift_runtimeSup_le P V d 1 hP hd (by norm_num) hV hmin hmult x
  have htarget := runtimeSup_congr_target P (realPotentialTarget V)
    (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) ht x
  have hb := htarget.symm.le.trans hbound
  change runtimeSup P _ x ≤ ENNReal.ofReal (A*(Real.log (n : ℝ)+2))
  by_cases hx0 : V x = 0
  · have hc : multiplicativeDriftRuntime d 1 V x = 0 := by
      simp [multiplicativeDriftRuntime,additiveDriftRuntime,multiplicativeDriftPotential,hx0]
    exact hb.trans (by simp [hc])
  · have hl := (hinit x hx0).2
    have hcert : multiplicativeDriftRuntime d 1 V x ≤ A*(Real.log (n : ℝ)+2) := by
      rw [multiplicativeDriftRuntime_eq_log_ratio V d 1 (by norm_num) x hx0]
      simp only [div_one]
      have hdinv : d⁻¹ = A := by simp [d,A,wittStandardLinearDriftRate]
      rw [hdinv]
      exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hA.le
    exact hb.trans (ENNReal.ofReal_le_ofReal hcert)

/-- Source T5.1 strict real tail with a uniform one-unit floor correction. -/
theorem onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1
    {n : ℕ} (hn : 4 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0)
    (offset : ℝ) [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (r : ℝ) (hr : 0 < r) :
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset))
        (onePlusOneTransition_stochastic
          (standardMutationRate_mem_unitInterval_linear (by omega : 2 ≤ n)).1
          (standardMutationRate_mem_unitInterval_linear (by omega : 2 ≤ n)).2
          (fun z => linearFitness w z + offset)) x)
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + offset)) x)
      (ENNReal.ofReal ((Real.exp 1 * (n : ℝ)) * (Real.log (n : ℝ) + 1 + r) + 1)) ≤
        ENNReal.ofReal (Real.exp (-r)) := by
  classical
  let P := onePlusOneTransition (standardMutationRate n) (fun z => linearFitness w z + offset)
  let target := finiteGlobalMaximizers (fun z => linearFitness w z + offset)
  let d := wittStandardLinearDriftRate n
  let A := Real.exp 1*(n : ℝ)
  let b := A*(Real.log (n : ℝ)+1+r)+1
  have hp := standardMutationRate_mem_unitInterval_linear (by omega : 2 ≤ n)
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp.1 hp.2 _
  have hd : 0 < d := wittStandardLinearDriftRate_pos (by omega)
  have hd1 : d ≤ 1 := wittStandardLinearDriftRate_le_one hn
  have hA : 0 < A := mul_pos (Real.exp_pos 1) (by exact_mod_cast (show 0 < n by omega))
  have hlogN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hbpos : 0 < b := by dsimp [b]; positivity
  obtain ⟨V,hV,ht,hinit,hmult⟩ := nonzeroAffine_standard_data hn w hw offset
  change runtimeTailMass (transitionTrajectoryMeasure P hP x)
    (transitionTrajectoryFirstHittingTime target x) (ENNReal.ofReal b) ≤ _
  by_cases hx : x ∈ target
  · have hz (path : ℕ → BitString n) : transitionTrajectoryFirstHittingTime target x path = 0 := by
      rw [transitionTrajectoryFirstHittingTime_eq_transitionTrajectoryHittingTime]
      have hh : transitionTrajectoryState x path 0 ∈ target := by simpa using hx
      simpa using transitionTrajectoryHittingTime_eq_ofReal_natCast_of_first_hit target x path 0 hh (by intro j hj; omega)
    simp [runtimeTailMass,runtimeTailEvent,hz]
  · have hxV : x ∉ realPotentialTarget V := by rwa [ht]
    have hmin : ∀ z, z ∉ realPotentialTarget V → 1 ≤ V z := fun z hz => (hinit z hz).1
    have hVpos : 0 < V x := lt_of_lt_of_le zero_lt_one (hinit x hxV).1
    let k : ℕ := ⌊b⌋₊
    have hround : b < (k : ℝ)+1 := Nat.lt_floor_add_one b
    have hkA : A*(1+Real.log (n : ℝ)+r) ≤ (k : ℝ) := by dsimp [b] at hround; linarith only [hround]
    have hkdiv : 1+Real.log (n : ℝ)+r ≤ (k : ℝ)/A := (le_div_iff₀ hA).2 (by nlinarith only [hkA])
    have hklog : Real.log (V x)+r ≤ d*(k : ℝ) := by
      have hl := (hinit x hxV).2
      have he : (k : ℝ)/A = d*(k : ℝ) := by simp [d,A,wittStandardLinearDriftRate,div_eq_mul_inv,mul_comm]
      rw [he] at hkdiv
      linarith only [hl,hkdiv]
    have hnat := multiplicativeDrift_firstHittingTime_tailMass_le P hP V d 1 hd.le hd1 (by norm_num) hmin hmult x hxV k
    have hgeom : V x*(1-d)^k ≤ Real.exp (-r) :=
      geometricPrefactorPow_le_exp_neg_of_log_add_le hVpos hd1 k r hklog
    have hnatural : runtimeTailMass (transitionTrajectoryMeasure P hP x)
        (transitionTrajectoryFirstHittingTime (realPotentialTarget V) x) (k : ENNReal) ≤ ENNReal.ofReal (Real.exp (-r)) :=
      hnat.trans (ENNReal.ofReal_le_ofReal (by simpa using hgeom))
    have hhit := transitionTrajectoryFirstHittingTime_congr_set (realPotentialTarget V) target ht x
    rw [hhit] at hnatural
    have hkB : (k : ENNReal) ≤ ENNReal.ofReal b := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Nat.floor_le hbpos.le)
    apply le_trans ?_ hnatural
    apply MeasureTheory.measure_mono
    intro path hpath
    exact lt_of_le_of_lt hkB hpath

end ECRuntime
