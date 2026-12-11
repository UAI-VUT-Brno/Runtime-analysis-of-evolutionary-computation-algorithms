import ECRuntime.HistoryMutationOptimumTransport
import ECRuntime.WittMutationRuntime
import ECRuntime.WittStandardRuntimeTailShift
import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory

namespace ECRuntime

/-!
# Stage 48: high-probability fixed-scale Witt runtime endpoint

Stage 47 closes the fixed-scale expectation layer on the verified mutation-rate regime
`p = c/n`, `0 < c <= 1`, `n >= 4`.  This module reuses the already compiler-promoted
generic multiplicative-drift survival theorem to obtain the matching sample-path tail.
No C2/C3, selection, or drift argument is reopened.

Writing

`q_n(c) = scaledLinearSingletonRate c n`,

the exact natural-threshold geometric estimate is

`P(T > k) <= e n * (1 - q_n(c))^k`.

The generic elementary conversion from Stage 41 then yields an exact-rate shifted tail
under

`q_n(c)^(-1) * (1 + log n + r) <= k`.

Finally, Stage 47 proved the finite inverse-rate inequality

`q_n(c)^(-1) <= (exp(c)/c) n`.

For `r >= 0`, this gives the literature-facing fixed-scale threshold

`(exp(c)/c) n (1 + log n + r) <= k`

and hence `P(T > k) <= exp(-r)`.
-/

/-- Infinite trajectory law of the `(1+1)` EA with scaled mutation rate `p=c/n` on an
arbitrary linear objective, restricted to the currently verified regime. -/
noncomputable def linearScaledTrajectoryMeasure
    {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (w : Fin n → ℝ)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) : Measure (ℕ → BitString n) :=
  transitionTrajectoryMeasure
    (onePlusOneTransition (scaledMutationRate c n) (linearFitness w))
    (onePlusOneTransition_stochastic
      (scaledMutationRate_nonneg hc0)
      (scaledMutationRate_le_one (by omega : 0 < n) (by
        have hnreal : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 1 ≤ n by omega)
        exact hc1.trans hnreal))
      (linearFitness w))
    x

/-- The exact scaled singleton drift rate is at most one on the verified interval. -/
theorem scaledLinearSingletonRate_le_one
    {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    scaledLinearSingletonRate c n ≤ 1 := by
  have hnpos : 0 < n := by omega
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hcn : c ≤ (n : ℝ) := hc1.trans hnreal
  have hp0 : 0 ≤ scaledMutationRate c n := scaledMutationRate_nonneg hc0
  have hp1 : scaledMutationRate c n ≤ 1 :=
    scaledMutationRate_le_one hnpos hcn
  unfold scaledLinearSingletonRate linearSingletonRate
  have hq0 : 0 ≤ 1 - scaledMutationRate c n := by linarith
  have hq1 : 1 - scaledMutationRate c n ≤ 1 := by linarith
  have hpow :
      (1 - scaledMutationRate c n) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ hq0 hq1
  calc
    scaledMutationRate c n * (1 - scaledMutationRate c n) ^ (n - 1) ≤
        scaledMutationRate c n * 1 :=
      mul_le_mul_of_nonneg_left hpow hp0
    _ = scaledMutationRate c n := by ring
    _ ≤ 1 := hp1

/-- Natural-threshold geometric tail for the conventional optimization time at the
scaled mutation rate `p=c/n`. -/
theorem wittMutation_firstHittingTime_tailMass_le_geometric_scaled_of_le_one
    {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hmono : NonincreasingLinearWeights w)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (hx : x ≠ allOnes n) (k : ℕ) :
    runtimeTailMass
        (linearScaledTrajectoryMeasure hn hc0.le hc1 w x)
        (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x)
        (k : ENNReal) ≤
      ENNReal.ofReal
        ((Real.exp 1 * (n : ℝ)) *
          (1 - scaledLinearSingletonRate c n) ^ k) := by
  have hnpos : 0 < n := by omega
  have hp0 : 0 < scaledMutationRate c n :=
    scaledMutationRate_pos hc0 hnpos
  have hp_le := scaledMutationRate_le_standardMutationRate_of_le_one
    hn hc0.le hc1
  have hp1 : scaledMutationRate c n < 1 :=
    lt_of_le_of_lt hp_le (standardMutationRate_lt_one (by omega : 2 ≤ n))
  let P := onePlusOneTransition (scaledMutationRate c n) (linearFitness w)
  let V := wittMutationLinearPotential (scaledMutationRate c n) w
  have hP : IsStochastic P := by
    dsimp [P]
    exact onePlusOneTransition_stochastic hp0.le hp1.le (linearFitness w)
  have hmin : ∀ z : BitString n,
      z ∉ realPotentialTarget V → (1 : ℝ) ≤ V z := by
    intro z hz
    dsimp [V]
    apply one_le_wittMutationLinearPotential_of_ne_allOnes hp0.le hp1 w z
    intro hall
    apply hz
    change wittMutationLinearPotential (scaledMutationRate c n) w z = 0
    rw [hall]
    exact wittMutationLinearPotential_allOnes (scaledMutationRate c n) w
  have hxTarget : x ∉ realPotentialTarget V := by
    intro hxt
    have hx0 : V x = 0 := by
      simpa [realPotentialTarget] using hxt
    apply hx
    dsimp [V] at hx0
    exact (wittMutationLinearPotential_eq_zero_iff hp0.le hp1 w x).mp hx0
  have hδ0 : 0 ≤ scaledLinearSingletonRate c n := by
    simpa [scaledLinearSingletonRate] using
      (linearSingletonRate_pos hp0 hp1).le
  have hδ1 : scaledLinearSingletonRate c n ≤ 1 :=
    scaledLinearSingletonRate_le_one hn hc0.le hc1
  have htail := multiplicativeDrift_firstHittingTime_tailMass_le
    P hP V (scaledLinearSingletonRate c n) 1
    hδ0 hδ1 (by norm_num)
    hmin
    (by
      dsimp [P, V]
      simpa [scaledLinearSingletonRate] using
        (wittMutation_hasMultiplicativeDriftLowerBound_scaled_of_le_one
          hn hc0.le hc1 w hw hmono))
    x hxTarget k
  have htarget : realPotentialTarget V = oneMaxTarget n := by
    dsimp [V]
    exact wittMutationLinearTarget_eq_oneMaxTarget_scaled hc0.le hp1 w
  have hhit :
      transitionTrajectoryFirstHittingTime (realPotentialTarget V) x =
        transitionTrajectoryFirstHittingTime (oneMaxTarget n) x :=
    transitionTrajectoryFirstHittingTime_congr_set
      (realPotentialTarget V) (oneMaxTarget n) htarget x
  have hVupper : V x ≤ Real.exp 1 * (n : ℝ) := by
    dsimp [V]
    exact wittMutationLinearPotential_scaled_le_en hn hc0.le hc1 w x
  have hq : 0 ≤ 1 - scaledLinearSingletonRate c n :=
    sub_nonneg.mpr hδ1
  have hscale :
      (1 : ℝ)⁻¹ * V x * (1 - scaledLinearSingletonRate c n) ^ k ≤
        (Real.exp 1 * (n : ℝ)) *
          (1 - scaledLinearSingletonRate c n) ^ k := by
    norm_num
    exact mul_le_mul_of_nonneg_right hVupper (pow_nonneg hq k)
  unfold linearScaledTrajectoryMeasure
  rw [← hhit]
  exact htail.trans (ENNReal.ofReal_le_ofReal hscale)

/-- Exact-rate shifted exponential tail.  This statement keeps the natural threshold in
terms of the reciprocal singleton rate and therefore needs no sign condition on `r`. -/
theorem wittMutation_firstHittingTime_tailMass_le_exp_shifted_exactRate
    {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hmono : NonincreasingLinearWeights w)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (hx : x ≠ allOnes n)
    (r : ℝ) (k : ℕ)
    (hk : (scaledLinearSingletonRate c n)⁻¹ *
        (1 + Real.log (n : ℝ) + r) ≤ (k : ℝ)) :
    runtimeTailMass
        (linearScaledTrajectoryMeasure hn hc0.le hc1 w x)
        (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x)
        (k : ENNReal) ≤
      ENNReal.ofReal (Real.exp (-r)) := by
  let A : ℝ := Real.exp 1 * (n : ℝ)
  let δ : ℝ := scaledLinearSingletonRate c n
  have hnpos : 0 < n := by omega
  have hnrealpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hApos : 0 < A := by
    dsimp [A]
    exact mul_pos (Real.exp_pos 1) hnrealpos
  have hlogA : Real.log A = 1 + Real.log (n : ℝ) := by
    dsimp [A]
    exact wittStandard_log_en hnpos
  have hp0 : 0 < scaledMutationRate c n :=
    scaledMutationRate_pos hc0 hnpos
  have hp_le := scaledMutationRate_le_standardMutationRate_of_le_one
    hn hc0.le hc1
  have hp1 : scaledMutationRate c n < 1 :=
    lt_of_le_of_lt hp_le (standardMutationRate_lt_one (by omega : 2 ≤ n))
  have hδpos : 0 < δ := by
    dsimp [δ, scaledLinearSingletonRate]
    exact linearSingletonRate_pos hp0 hp1
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact scaledLinearSingletonRate_le_one hn hc0.le hc1
  have hthreshold0 :
      1 + Real.log (n : ℝ) + r ≤ δ * (k : ℝ) := by
    have hscaled := mul_le_mul_of_nonneg_left hk hδpos.le
    dsimp [δ] at hscaled ⊢
    have hδne : scaledLinearSingletonRate c n ≠ 0 := by
      exact ne_of_gt (by
        simpa [scaledLinearSingletonRate] using
          (linearSingletonRate_pos hp0 hp1))
    calc
      1 + Real.log (n : ℝ) + r =
          scaledLinearSingletonRate c n *
            ((scaledLinearSingletonRate c n)⁻¹ *
              (1 + Real.log (n : ℝ) + r)) := by
        field_simp [hδne]
      _ ≤ scaledLinearSingletonRate c n * (k : ℝ) := hscaled
  have hthreshold : Real.log A + r ≤ δ * (k : ℝ) := by
    rw [hlogA]
    exact hthreshold0
  have hreal : A * (1 - δ) ^ k ≤ Real.exp (-r) :=
    geometricPrefactorPow_le_exp_neg_of_log_add_le
      hApos hδ1 k r hthreshold
  have hgeo := wittMutation_firstHittingTime_tailMass_le_geometric_scaled_of_le_one
    hn hc0 hc1 w hw hmono x hx k
  have hreal' :
      (Real.exp 1 * (n : ℝ)) *
          (1 - scaledLinearSingletonRate c n) ^ k ≤ Real.exp (-r) := by
    change A * (1 - δ) ^ k ≤ Real.exp (-r)
    exact hreal
  exact hgeo.trans (ENNReal.ofReal_le_ofReal hreal')

/-- Literature-facing shifted tail with the finite Stage-47 coefficient
`(exp(c)/c) n`.  The usual high-probability parameter is taken nonnegative. -/
theorem wittMutation_firstHittingTime_tailMass_le_exp_shifted_scaled_of_le_one
    {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hmono : NonincreasingLinearWeights w)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (hx : x ≠ allOnes n)
    (r : ℝ) (hr : 0 ≤ r) (k : ℕ)
    (hk : (wittMutationLeadingRuntimeFactor c * (n : ℝ)) *
        (1 + Real.log (n : ℝ) + r) ≤ (k : ℝ)) :
    runtimeTailMass
        (linearScaledTrajectoryMeasure hn hc0.le hc1 w x)
        (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x)
        (k : ENNReal) ≤
      ENNReal.ofReal (Real.exp (-r)) := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnreal
  have hfactor : 0 ≤ 1 + Real.log (n : ℝ) + r := by
    linarith
  have hrate := scaledLinearSingletonRate_inv_le_leadingFactor_mul_n
    hn hc0 hc1
  have hexact :
      (scaledLinearSingletonRate c n)⁻¹ *
          (1 + Real.log (n : ℝ) + r) ≤ (k : ℝ) := by
    calc
      (scaledLinearSingletonRate c n)⁻¹ *
          (1 + Real.log (n : ℝ) + r) ≤
        (wittMutationLeadingRuntimeFactor c * (n : ℝ)) *
          (1 + Real.log (n : ℝ) + r) :=
        mul_le_mul_of_nonneg_right hrate hfactor
      _ ≤ (k : ℝ) := hk
  exact wittMutation_firstHittingTime_tailMass_le_exp_shifted_exactRate
    hn hc0 hc1 w hw hmono x hx r k hexact



private theorem oneBit_drift (p : ℝ) (w g : Fin 1 → ℝ)
    (hw : PositiveLinearWeights w) (x : BitString 1) :
    driftAt (onePlusOneTransition p (linearFitness w)) (linearErrorPotential g) x =
      p * linearErrorPotential g x := by
  classical
  rw [onePlusOneTransition_drift_eq_mask_sum]
  have hu : (Finset.univ : Finset (MutationMask 1)) = {∅, {0}} := by decide
  rw [hu, Finset.sum_pair (by decide : (∅ : MutationMask 1) ≠ {0})]
  have he : selectedAfterMask (linearFitness w) x ∅ = x := by
    simp [selectedAfterMask, elitistSelect]
  rw [he, sub_self, mul_zero, zero_add]
  have hw0 : 0 < w 0 := hw 0
  have hx : x = fun _ : Fin 1 => x 0 := by ext i; fin_cases i; rfl
  rw [hx]
  cases h : x 0 <;>
    simp [mutationMaskWeight, selectedAfterMask, mutateWithMask, elitistSelect,
      linearFitness, linearErrorPotential, bitValueReal, hw0.le, not_le.mpr hw0]


private theorem adaptive_runtime_data {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w) :
    let V := linearErrorPotential (wittAdaptivePotentialWeight p alpha w)
    let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
    (0 < d ∧ d ≤ 1 ∧ d ≤ Real.log alpha) ∧ (∀ z, 0 ≤ V z) ∧
      realPotentialTarget V = oneMaxTarget n ∧
      (∀ z, z ∉ realPotentialTarget V → 1 ≤ V z) ∧
      HasMultiplicativeDriftLowerBound (onePlusOneTransition p (linearFitness w)) V d := by
  classical
  let g := wittAdaptivePotentialWeight p alpha w
  let V := linearErrorPotential g
  let s : ℝ := (1 - p) ^ (n - 1)
  let d := p * s * (1 - 1 / alpha)
  have halpha : 0 < alpha := lt_trans zero_lt_one ha
  have hs : 0 < s := pow_pos (sub_pos.mpr hp1) _
  have haInv : 1 / alpha < 1 := (div_lt_one halpha).2 ha
  have hslack : 0 < 1 - 1 / alpha := sub_pos.mpr haInv
  have hd : 0 < d := mul_pos (mul_pos hp0 hs) hslack
  have hps : p * s ≤ 1 := by
    calc
      p * s ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith only [hp0])) hp0.le
      _ ≤ 1 := by simpa using hp1.le
  have hds : d ≤ 1 - 1 / alpha := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hps hslack.le
  have hd1 : d ≤ 1 := hds.trans (by have := div_pos zero_lt_one halpha; linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos zero_lt_one halpha)
  rw [Real.log_div one_ne_zero halpha.ne', Real.log_one, zero_sub] at hlog
  have hdlog : d ≤ Real.log alpha := by linarith only [hds, hlog]
  have hg : ∀ i, 1 ≤ g i := fun i => (wittAdaptivePotentialWeight_geometry hp0 hp1 ha w hw hm).1 i |>.1
  have hV : ∀ z, 0 ≤ V z := linearErrorPotential_nonneg g (fun i => (zero_le_one.trans (hg i)))
  have htarget : realPotentialTarget V = oneMaxTarget n := by
    rw [oneMaxTarget_eq_singleton]
    ext z
    change V z = 0 ↔ z = allOnes n
    constructor
    · intro hz
      apply (zeroCount_eq_zero_iff_allOnes z).1
      have hc := zeroCount_le_linearErrorPotential g hg z
      change (zeroCount z : ℝ) ≤ V z at hc
      rw [hz] at hc
      have : zeroCount z ≤ 0 := by exact_mod_cast hc
      omega
    · intro hz
      subst z
      exact linearErrorPotential_allOnes g
  have hmin : ∀ z, z ∉ realPotentialTarget V → 1 ≤ V z := by
    intro z hz
    apply (wittAdaptivePotential_initial_bounds hn hp0 hp1 ha w hw hm z ?_).1
    intro hall
    apply hz
    change V z = 0
    rw [hall]
    exact linearErrorPotential_allOnes g
  refine ⟨⟨hd, hd1, hdlog⟩, hV, htarget, hmin, ?_⟩
  intro z _
  by_cases hn2 : 2 ≤ n
  · exact wittAdaptivePotential_drift_lower hn2 hp0 hp1 ha w hw hm z
  · have hn1 : n = 1 := by omega
    subst n
    change p * (1 - p) ^ (1 - 1) * (1 - 1 / alpha) * V z ≤ _
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc
      p * (1 - 1 / alpha) * V z ≤ p * V z :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hp0.le (div_pos zero_lt_one halpha).le]) (hV z)
      _ = _ := (oneBit_drift p w g hw z).symm

private noncomputable def adaptive_source_b (n : ℕ) (p alpha r : ℝ) : ℝ :=
  let s := (1 - p) ^ (n - 1)
  s⁻¹ * ((n : ℝ) * alpha ^ 2 * s⁻¹ / (alpha - 1) +
    alpha * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + r) /
      ((alpha - 1) * p))

private theorem adaptive_source_b_eq (n : ℕ) {p alpha : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha) (r : ℝ) :
    adaptive_source_b n p alpha r =
      ((n : ℝ) * alpha * p / (1 - p) ^ (n - 1) +
        Real.log ((1 - p) ^ (n - 1) / p) + r) /
          (p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)) := by
  have halpha : 0 < alpha := lt_trans zero_lt_one ha
  have hs : 0 < (1 - p) ^ (n - 1) := pow_pos (sub_pos.mpr hp1) _
  have hlog : Real.log ((1 - p) ^ (n - 1) / p) =
      Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) := by
    rw [Real.log_div hs.ne' hp0.ne', Real.log_div one_ne_zero hp0.ne', Real.log_one, Real.log_pow]
    ring
  rw [hlog]
  unfold adaptive_source_b
  field_simp [hp0.ne', halpha.ne', hs.ne', (sub_pos.mpr ha).ne']
  ring


/-- Actual all-start source b(1) bound for the adaptive potential on positive sorted weights. -/
theorem wittAdaptive_runtimeSup_le_source_b1 {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w)
    (x : BitString n) :
    let s : ℝ := (1 - p) ^ (n - 1)
    let b : ℝ := s⁻¹ * ((n : ℝ) * alpha ^ 2 * s⁻¹ / (alpha - 1) +
      alpha * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + 1) /
        ((alpha - 1) * p))
    runtimeSup (onePlusOneTransition p (linearFitness w)) (oneMaxTarget n) x ≤ ENNReal.ofReal b := by
  classical
  let P := onePlusOneTransition p (linearFitness w)
  let V := linearErrorPotential (wittAdaptivePotentialWeight p alpha w)
  let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
  let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
  obtain ⟨⟨hd, _, _⟩, hV, htarget, hmin, hmult⟩ := adaptive_runtime_data hn hp0 hp1 ha w hw hm
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp0.le hp1.le (linearFitness w)
  have hbound := multiplicativeDrift_runtimeSup_le P V d 1 hP hd (by norm_num) hV hmin hmult x
  have heq := runtimeSup_congr_target P (realPotentialTarget V) (oneMaxTarget n) htarget x
  have hboundMax := heq.symm.le.trans hbound
  change runtimeSup P (oneMaxTarget n) x ≤ ENNReal.ofReal (adaptive_source_b n p alpha 1)
  by_cases hx0 : V x = 0
  · have hc : multiplicativeDriftRuntime d 1 V x = 0 := by
      simp [multiplicativeDriftRuntime, additiveDriftRuntime, multiplicativeDriftPotential, hx0]
    exact hboundMax.trans (by simp [hc])
  · have hx : x ≠ allOnes n := by
      intro hall
      apply hx0
      rw [hall]
      exact linearErrorPotential_allOnes _
    have hlog := (wittAdaptivePotential_initial_bounds hn hp0 hp1 ha w hw hm x hx).2
    change Real.log (V x) ≤ L - Real.log alpha at hlog
    have hlogalpha : 0 < Real.log alpha := Real.log_pos ha
    have hscalar : multiplicativeDriftRuntime d 1 V x ≤ adaptive_source_b n p alpha 1 := by
      rw [multiplicativeDriftRuntime_eq_log_ratio V d 1 (by norm_num) x hx0,
        adaptive_source_b_eq n hp0 hp1 ha 1]
      simp only [div_one]
      change d⁻¹ * (1 + Real.log (V x)) ≤ (L + 1) / d
      rw [div_eq_mul_inv, mul_comm (L + 1)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlog, hlogalpha]) (inv_nonneg.mpr hd.le)
    exact hboundMax.trans (ENNReal.ofReal_le_ofReal hscalar)

/-- Actual strict real source b(r) first-hit tail on positive sorted weights. -/
theorem wittAdaptive_firstHittingTime_tailMass_le_source_br {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (r : ℝ) (hr : 0 < r) :
    let s : ℝ := (1 - p) ^ (n - 1)
    let b : ℝ := s⁻¹ * ((n : ℝ) * alpha ^ 2 * s⁻¹ / (alpha - 1) +
      alpha * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + r) /
        ((alpha - 1) * p))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition p (linearFitness w))
        (onePlusOneTransition_stochastic hp0.le hp1.le (linearFitness w)) x)
      (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-r)) := by
  classical
  let P := onePlusOneTransition p (linearFitness w)
  let hP : IsStochastic P := onePlusOneTransition_stochastic hp0.le hp1.le (linearFitness w)
  let V := linearErrorPotential (wittAdaptivePotentialWeight p alpha w)
  let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
  let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
  let b := adaptive_source_b n p alpha r
  obtain ⟨⟨hd, hd1, hdlog⟩, hV, htarget, hmin, hmult⟩ := adaptive_runtime_data hn hp0 hp1 ha w hw hm
  change runtimeTailMass (transitionTrajectoryMeasure P hP x)
    (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x) (ENNReal.ofReal b) ≤ _
  have hZne : allZeros n ≠ allOnes n := by
    intro he
    have hh := congrFun he (⟨0, hn⟩ : Fin n)
    simp [allZeros, allOnes] at hh
  have hZ := wittAdaptivePotential_initial_bounds hn hp0 hp1 ha w hw hm (allZeros n) hZne
  have hZlog : 0 ≤ Real.log (V (allZeros n)) := Real.log_nonneg hZ.1
  have hZup : Real.log (V (allZeros n)) ≤ L - Real.log alpha := hZ.2
  have hlogalpha : 0 < Real.log alpha := Real.log_pos ha
  have hL : 0 < L := by linarith only [hZlog, hZup, hlogalpha]
  have hbEq : b = (L + r) / d := adaptive_source_b_eq n hp0 hp1 ha r
  have hbpos : 0 < b := by rw [hbEq]; exact div_pos (add_pos hL hr) hd
  by_cases hxT : x ∈ oneMaxTarget n
  · have hzero (path : ℕ → BitString n) : transitionTrajectoryFirstHittingTime (oneMaxTarget n) x path = 0 := by
      rw [transitionTrajectoryFirstHittingTime_eq_transitionTrajectoryHittingTime]
      have hh : transitionTrajectoryState x path 0 ∈ oneMaxTarget n := by simpa using hxT
      simpa using transitionTrajectoryHittingTime_eq_ofReal_natCast_of_first_hit
        (oneMaxTarget n) x path 0 hh (by intro j hj; omega)
    simp [runtimeTailMass, runtimeTailEvent, hzero]
  · have hxV : x ∉ realPotentialTarget V := by rwa [htarget]
    have hx : x ≠ allOnes n := by
      intro hall
      apply hxT
      rw [oneMaxTarget_eq_singleton]
      exact Set.mem_singleton_iff.mpr hall
    have hinit := wittAdaptivePotential_initial_bounds hn hp0 hp1 ha w hw hm x hx
    have hV1 : 1 ≤ V x := hinit.1
    have hVpos : 0 < V x := lt_of_lt_of_le zero_lt_one hV1
    have hlog : Real.log (V x) ≤ L - Real.log alpha := hinit.2
    have hb : 0 ≤ b := hbpos.le
    have hdb : d * b = L + r := by
      rw [hbEq]
      field_simp [show d ≠ 0 from hd.ne']
    let k : ℕ := ⌊b⌋₊
    have hround : b ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one b).le
    have hscaled := mul_le_mul_of_nonneg_left hround hd.le
    rw [hdb] at hscaled
    have hklog : Real.log (V x) + r ≤ d * (k : ℝ) := by
      nlinarith only [hscaled, hlog, hdlog]
    have hnat := multiplicativeDrift_firstHittingTime_tailMass_le P hP V d 1
      hd.le hd1 (by norm_num) hmin hmult x hxV k
    have hgeom : V x * (1 - d) ^ k ≤ Real.exp (-r) :=
      geometricPrefactorPow_le_exp_neg_of_log_add_le hVpos hd1 k r hklog
    have hnatural : runtimeTailMass (transitionTrajectoryMeasure P hP x)
        (transitionTrajectoryFirstHittingTime (realPotentialTarget V) x) (k : ENNReal) ≤
          ENNReal.ofReal (Real.exp (-r)) :=
      hnat.trans (ENNReal.ofReal_le_ofReal (by simpa using hgeom))
    have hkB : (k : ENNReal) ≤ ENNReal.ofReal b := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Nat.floor_le hb)
    have hsub : runtimeTailEvent (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x) (ENNReal.ofReal b) ⊆
        runtimeTailEvent (transitionTrajectoryFirstHittingTime (oneMaxTarget n) x) (k : ENNReal) := by
      intro path hp
      exact lt_of_le_of_lt hkB hp
    have hhit := transitionTrajectoryFirstHittingTime_congr_set
      (realPotentialTarget V) (oneMaxTarget n) htarget x
    rw [hhit] at hnatural
    exact (measure_mono hsub).trans hnatural




private theorem nonzeroAffine_runtime_data {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (c : ℝ) :
    let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
    let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
    ∃ V : BitString n → ℝ,
      (0 < d ∧ d ≤ 1 ∧ d ≤ Real.log alpha ∧ 0 < L) ∧ (∀ z, 0 ≤ V z) ∧
      realPotentialTarget V = finiteGlobalMaximizers (fun z => linearFitness w z + c) ∧
      (∀ z, z ∉ realPotentialTarget V → 1 ≤ V z ∧ Real.log (V z) ≤ L - Real.log alpha) ∧
      HasMultiplicativeDriftLowerBound (onePlusOneTransition p (fun z => linearFitness w z + c)) V d := by
  classical
  obtain ⟨e, a, haPos, haMono, hk, hmax⟩ := onePlusOne_affine_normalization w hw c
  let Q := onePlusOneTransition p (linearFitness a)
  let P := onePlusOneTransition p (fun z => linearFitness w z + c)
  let V := linearErrorPotential (wittAdaptivePotentialWeight p alpha a)
  let U : BitString n → ℝ := fun x => V (e x)
  let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
  obtain ⟨⟨hd, hd1, hdlog⟩, hV, ht, hmin, hmult⟩ := adaptive_runtime_data hn hp0 hp1 ha a haPos haMono
  have hzero (z : BitString n) : V z = 0 ↔ z = allOnes n := by
    change z ∈ realPotentialTarget V ↔ z = allOnes n
    rw [ht, oneMaxTarget_eq_singleton]
    rfl
  have htarget : realPotentialTarget U = finiteGlobalMaximizers (fun z => linearFitness w z + c) := by
    ext x
    change V (e x) = 0 ↔ x ∈ finiteGlobalMaximizers (fun z => linearFitness w z + c)
    exact (hzero (e x)).trans (hmax x).symm
  have hdrop (x : BitString n) : driftAt P U x = driftAt Q V (e x) := by
    unfold driftAt expectedValueAfter
    change V (e x) - (∑ y, P x y * V (e y)) = V (e x) - (∑ y, Q (e x) y * V y)
    congr 1
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    exact congrArg (fun t : ℝ => t * V (e y)) (hk p x y).symm
  have hinit (x : BitString n) (hx : x ∉ realPotentialTarget U) :
      1 ≤ U x ∧ Real.log (U x) ≤ L - Real.log alpha := by
    apply wittAdaptivePotential_initial_bounds hn hp0 hp1 ha a haPos haMono (e x)
    intro hh
    exact hx ((hzero (e x)).2 hh)
  have hZne : allZeros n ≠ allOnes n := by
    intro he
    have hh := congrFun he (⟨0, hn⟩ : Fin n)
    simp [allZeros, allOnes] at hh
  have hZ := wittAdaptivePotential_initial_bounds hn hp0 hp1 ha a haPos haMono (allZeros n) hZne
  have hZlog : 0 ≤ Real.log (V (allZeros n)) := Real.log_nonneg hZ.1
  have hZup : Real.log (V (allZeros n)) ≤ L - Real.log alpha := hZ.2
  have hLa : 0 < Real.log alpha := Real.log_pos ha
  have hL : 0 < L := by linarith only [hZlog, hZup, hLa]
  refine ⟨U, ⟨hd, hd1, hdlog, hL⟩, (fun z => hV (e z)), htarget, hinit, ?_⟩
  intro x hx
  exact (hmult (e x) hx).trans_eq (hdrop x).symm

open scoped Classical

/-- Exact source T4.1 mean bound for every nonzero affine objective and every start. -/
theorem onePlusOne_nonzeroAffine_runtimeSup_le_source_b1 {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (c : ℝ)
    (x : BitString n) :
    let s : ℝ := (1 - p) ^ (n - 1)
    let b : ℝ := s⁻¹ * ((n : ℝ) * alpha ^ 2 * s⁻¹ / (alpha - 1) +
      alpha * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + 1) /
        ((alpha - 1) * p))
    runtimeSup (onePlusOneTransition p (fun z => linearFitness w z + c)) (finiteGlobalMaximizers (fun z => linearFitness w z + c)) x ≤ ENNReal.ofReal b := by
  classical
  let P := onePlusOneTransition p (fun z => linearFitness w z + c)
  let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
  let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
  obtain ⟨V, ⟨hd, _, _, _⟩, hV, ht, hinit, hmult⟩ := nonzeroAffine_runtime_data hn hp0 hp1 ha w hw c
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp0.le hp1.le _
  have hmin : ∀ z, z ∉ realPotentialTarget V → 1 ≤ V z := fun z hz => (hinit z hz).1
  have hbound := multiplicativeDrift_runtimeSup_le P V d 1 hP hd (by norm_num) hV hmin hmult x
  have heq := runtimeSup_congr_target P (realPotentialTarget V)
    (finiteGlobalMaximizers (fun z => linearFitness w z + c)) ht x
  have hb := heq.symm.le.trans hbound
  change runtimeSup P (finiteGlobalMaximizers (fun z => linearFitness w z + c)) x ≤
    ENNReal.ofReal (adaptive_source_b n p alpha 1)
  by_cases hx0 : V x = 0
  · have hc : multiplicativeDriftRuntime d 1 V x = 0 := by
      simp [multiplicativeDriftRuntime, additiveDriftRuntime, multiplicativeDriftPotential, hx0]
    exact hb.trans (by simp [hc])
  · have hx : x ∉ realPotentialTarget V := hx0
    have hl : Real.log (V x) ≤ L - Real.log alpha := (hinit x hx).2
    have hla : 0 < Real.log alpha := Real.log_pos ha
    have hs : multiplicativeDriftRuntime d 1 V x ≤ adaptive_source_b n p alpha 1 := by
      rw [multiplicativeDriftRuntime_eq_log_ratio V d 1 (by norm_num) x hx0,
        adaptive_source_b_eq n hp0 hp1 ha 1]
      simp only [div_one]
      change d⁻¹ * (1 + Real.log (V x)) ≤ (L + 1) / d
      rw [div_eq_mul_inv, mul_comm (L + 1)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hl, hla]) (inv_nonneg.mpr hd.le)
    exact hb.trans (ENNReal.ofReal_le_ofReal hs)

/-- Exact source T4.1 strict real-threshold tail for the original nonzero affine kernel. -/
theorem onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (c : ℝ)
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (x : BitString n) (r : ℝ) (hr : 0 < r) :
    let s : ℝ := (1 - p) ^ (n - 1)
    let b : ℝ := s⁻¹ * ((n : ℝ) * alpha ^ 2 * s⁻¹ / (alpha - 1) +
      alpha * (Real.log (1 / p) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - p) + r) /
        ((alpha - 1) * p))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition p (fun z => linearFitness w z + c))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + c)) x)
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + c)) x) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-r)) := by
  classical
  let P := onePlusOneTransition p (fun z => linearFitness w z + c)
  let hP : IsStochastic P := onePlusOneTransition_stochastic hp0.le hp1.le _
  let target := finiteGlobalMaximizers (fun z => linearFitness w z + c)
  let d := p * (1 - p) ^ (n - 1) * (1 - 1 / alpha)
  let L := (n : ℝ) * alpha * p / (1 - p) ^ (n - 1) + Real.log ((1 - p) ^ (n - 1) / p)
  let b := adaptive_source_b n p alpha r
  obtain ⟨V, ⟨hd, hd1, hdlog, hL⟩, hV, ht, hinit, hmult⟩ := nonzeroAffine_runtime_data hn hp0 hp1 ha w hw c
  have hmin : ∀ z, z ∉ realPotentialTarget V → 1 ≤ V z := fun z hz => (hinit z hz).1
  have hbEq : b = (L + r) / d := adaptive_source_b_eq n hp0 hp1 ha r
  have hbpos : 0 < b := by rw [hbEq]; exact div_pos (add_pos hL hr) hd
  change runtimeTailMass (transitionTrajectoryMeasure P hP x)
    (transitionTrajectoryFirstHittingTime target x) (ENNReal.ofReal b) ≤ _
  by_cases hx : x ∈ target
  · have hzero (path : ℕ → BitString n) : transitionTrajectoryFirstHittingTime target x path = 0 := by
      rw [transitionTrajectoryFirstHittingTime_eq_transitionTrajectoryHittingTime]
      have hh : transitionTrajectoryState x path 0 ∈ target := by simpa using hx
      simpa using transitionTrajectoryHittingTime_eq_ofReal_natCast_of_first_hit
        target x path 0 hh (by intro j hj; omega)
    simp [runtimeTailMass, runtimeTailEvent, hzero]
  · have hxV : x ∉ realPotentialTarget V := by rwa [ht]
    have hV1 := (hinit x hxV).1
    have hVpos : 0 < V x := lt_of_lt_of_le zero_lt_one hV1
    have hl : Real.log (V x) ≤ L - Real.log alpha := (hinit x hxV).2
    have hdb : d * b = L + r := by
      rw [hbEq]
      field_simp [show d ≠ 0 from hd.ne']
    let k : ℕ := ⌊b⌋₊
    have hround : b ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one b).le
    have hscaled := mul_le_mul_of_nonneg_left hround hd.le
    rw [hdb] at hscaled
    have hklog : Real.log (V x) + r ≤ d * (k : ℝ) := by nlinarith only [hscaled, hl, hdlog]
    have hnat := multiplicativeDrift_firstHittingTime_tailMass_le P hP V d 1
      hd.le hd1 (by norm_num) hmin hmult x hxV k
    have hgeom : V x * (1 - d) ^ k ≤ Real.exp (-r) :=
      geometricPrefactorPow_le_exp_neg_of_log_add_le hVpos hd1 k r hklog
    have hnatural : runtimeTailMass (transitionTrajectoryMeasure P hP x)
        (transitionTrajectoryFirstHittingTime (realPotentialTarget V) x) (k : ENNReal) ≤
          ENNReal.ofReal (Real.exp (-r)) :=
      hnat.trans (ENNReal.ofReal_le_ofReal (by simpa using hgeom))
    have hkB : (k : ENNReal) ≤ ENNReal.ofReal b := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Nat.floor_le hbpos.le)
    have hsub : runtimeTailEvent (transitionTrajectoryFirstHittingTime target x) (ENNReal.ofReal b) ⊆
        runtimeTailEvent (transitionTrajectoryFirstHittingTime target x) (k : ENNReal) := by
      intro path hp
      exact lt_of_le_of_lt hkB hp
    have hhit := transitionTrajectoryFirstHittingTime_congr_set (realPotentialTarget V) target ht x
    rw [hhit] at hnatural
    exact (measure_mono hsub).trans hnatural

end ECRuntime
