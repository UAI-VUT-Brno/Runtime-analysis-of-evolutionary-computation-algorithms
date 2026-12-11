import ECRuntime.OneMaxInitializedRuntimeLower
import ECRuntime.GenericFixedTargetAdditiveDriftLower
import ECRuntime.UniformMutationExact

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
namespace ECRuntime

private theorem shiftedNatTailSum_le (u : ENNReal)
    (hu : u = ⊤ ∨ ∃ k : ℕ, u = (k : ENNReal)) (m : ℕ) :
    (∑' t : ℕ, if ((m + t : ℕ) : ENNReal) < u then (1 : ENNReal) else 0) ≤ u := by
  classical
  rcases hu with rfl | ⟨k, rfl⟩
  · exact le_top
  · calc
      _ ≤ ∑' j : ℕ, if (j : ENNReal) < (k : ENNReal) then (1 : ENNReal) else 0 :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun t : ℕ => m + t)
          (by intro a b h; exact Nat.add_left_cancel h) _
      _ = (k : ENNReal) := by
        have he (j : ℕ) : ((j : ENNReal) < (k : ENNReal)) ↔ j < k := by norm_cast
        simp_rw [he]
        rw [tsum_eq_sum (s := Finset.range k) (by
          intro j hj
          have hn : ¬ j < k := fun h => hj (Finset.mem_range.mpr h)
          simp [hn])]
        have hf : (Finset.range k).filter (fun j => j < k) = Finset.range k := by
          ext j
          simp
        simp [hf]

private theorem shiftedTailMassSum_le_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → ENNReal) (hT : Measurable T) (hNat : IsNatOrTopValued T) (μ : Measure Ω) (m : ℕ) :
    (∑' t : ℕ, μ {ω | ((m + t : ℕ) : ENNReal) < T ω}) ≤ ∫⁻ ω, T ω ∂μ := by
  classical
  let f : ℕ → Ω → ENNReal := fun t ω => if ((m + t : ℕ) : ENNReal) < T ω then 1 else 0
  have hs (t : ℕ) : MeasurableSet {ω | ((m + t : ℕ) : ENNReal) < T ω} :=
    measurableSet_lt measurable_const hT
  have hf (t : ℕ) : Measurable (f t) := Measurable.ite (hs t) measurable_const measurable_const
  have hi (t : ℕ) : (∫⁻ ω, f t ω ∂μ) = μ {ω | ((m + t : ℕ) : ENNReal) < T ω} := by
    have he : f t = ({ω | ((m + t : ℕ) : ENNReal) < T ω} : Set Ω).indicator (fun _ => (1 : ENNReal)) := by
      funext ω
      simp only [f, Set.indicator_apply, Set.mem_setOf_eq]
    rw [he]
    exact lintegral_indicator_fun_one (hs t)
  calc
    _ = ∫⁻ ω, ∑' t : ℕ, f t ω ∂μ := by
      rw [lintegral_tsum (fun t => (hf t).aemeasurable)]
      simp_rw [hi]
    _ ≤ ∫⁻ ω, T ω ∂μ := by
      apply lintegral_mono
      intro ω
      exact shiftedNatTailSum_le (T ω) (hNat ω) m

private theorem historyQueryIndex_tail {n : ℕ} (z : BitString n) (N : ℕ) :
    {path : ℕ → BitString n | (N : ENNReal) <
      transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path} =
      historyMutationTargetAvoidanceEvent z N := by
  classical
  ext path
  have he := Set.ext_iff.mp (runtimeTailEvent_historyMutationTargetEvaluationCount_succ z N) path
  simpa only [runtimeTailEvent, Set.mem_setOf_eq, historyMutationTargetEvaluationCount,
    Nat.cast_add, Nat.cast_one,
    ENNReal.add_lt_add_iff_right (by norm_num : (1 : ENNReal) ≠ ⊤)] using he

private theorem minimumPolicy_uniform_shiftedAvoidance {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m t : ℕ) :
    uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m
      (historyMutationAvoidanceEvent n (m + t)) =
    (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ *
      ∑ h : Fin (m + 1) → BitString n,
        ENNReal.ofReal (minOneMaxSurvival p t (h (historyMinimumCountIndex h))) := by
  classical
  simp only [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul]
  apply congrArg (fun a : ENNReal => (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ * a)
  apply Finset.sum_congr rfl
  intro h _
  rw [historyMutationTrajectoryMeasure_avoidance, historyMutationAvoidance_minimumCountPolicy hp0 hpHalf]

private theorem uniformHistoryQueryIndex_lintegral_ge_uniformBestRuntime {n : ℕ} {p : ℝ}
    (π : MutationHistoryParentPolicy n) (z : BitString n)
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m : ℕ) :
    (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ *
      (∑ h : Fin (m + 1) → BitString n,
        runtimeSup (onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ)))
          {allZeros n} (h (historyMinimumCountIndex h))) ≤
    ∫⁻ path : ℕ → BitString n,
      transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
      ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  let P := onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ))
  let T : (ℕ → BitString n) → ENNReal := fun path =>
    transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  let μ := uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
  let c : ENNReal := (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹
  let f : (Fin (m + 1) → BitString n) → ℕ → ENNReal := fun h t =>
    ENNReal.ofReal (minOneMaxSurvival p t (h (historyMinimumCountIndex h)))
  have hP := onePlusOneTransition_stochastic hp0 hp1 (fun y : BitString n => -(oneCount y : ℝ))
  have hlevel : ({allZeros n} : Set (BitString n))ᶜ = {y | 0 < oneCount y} := by
    ext y
    change y ≠ allZeros n ↔ 0 < oneCount y
    exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point y))).symm
  have hruntime (h : Fin (m + 1) → BitString n) :
      runtimeSup P {allZeros n} (h (historyMinimumCountIndex h)) = ∑' t : ℕ, f h t := by
    rw [candidate_runtimeSup_eq_survival_tsum P {allZeros n} hP]
    apply tsum_congr
    intro t
    have hs : finiteLevelSurvival P ({allZeros n} : Set (BitString n))ᶜ t
        (h (historyMinimumCountIndex h)) = minOneMaxSurvival p t (h (historyMinimumCountIndex h)) :=
      finiteLevelSurvival_level_congr P _ _ hlevel t _
    exact congrArg ENNReal.ofReal hs
  have hswap : (∑ h : Fin (m + 1) → BitString n, ∑' t : ℕ, f h t) =
      ∑' t : ℕ, ∑ h : Fin (m + 1) → BitString n, f h t := by
    calc
      _ = ∑' h : Fin (m + 1) → BitString n, ∑' t : ℕ, f h t := by rw [tsum_fintype]
      _ = ∑' t : ℕ, ∑' h : Fin (m + 1) → BitString n, f h t := ENNReal.tsum_comm
      _ = _ := by apply tsum_congr; intro t; rw [tsum_fintype]
  have hNat : IsNatOrTopValued T := by
    intro path
    exact isNatOrTopValued_transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  change c * (∑ h : Fin (m + 1) → BitString n,
    runtimeSup P {allZeros n} (h (historyMinimumCountIndex h))) ≤ ∫⁻ path, T path ∂μ
  calc
    _ = c * (∑ h : Fin (m + 1) → BitString n, ∑' t : ℕ, f h t) := by simp_rw [hruntime]
    _ = c * (∑' t : ℕ, ∑ h : Fin (m + 1) → BitString n, f h t) := by rw [hswap]
    _ = ∑' t : ℕ, c * (∑ h : Fin (m + 1) → BitString n, f h t) := ENNReal.tsum_mul_left.symm
    _ = ∑' t : ℕ, uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m
        (historyMutationAvoidanceEvent n (m + t)) := by
      apply tsum_congr
      intro t
      exact (minimumPolicy_uniform_shiftedAvoidance hp0 hpHalf hp1 m t).symm
    _ ≤ ∑' t : ℕ, μ {path | ((m + t : ℕ) : ENNReal) < T path} := by
      apply ENNReal.tsum_le_tsum
      intro t
      change _ ≤ uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
        {path | ((m + t : ℕ) : ENNReal) < transitionTrajectoryFirstHittingTime
          ({z} : Set (BitString n)) (path 0) path}
      rw [historyQueryIndex_tail]
      exact uniformHistoryMutationTrajectory_arbitraryTarget_comparison π z hp0 hpHalf hp1 m (m + t)
    _ ≤ ∫⁻ path, T path ∂μ :=
      shiftedTailMassSum_le_lintegral T (measurable_historyMutationTargetQueryIndex z) hNat μ m

/-- Genuine initialized Algorithm2 query-index mean lower bound throughout
the source small-rate envelope. All history policies, targets and initialization
sizes are retained, with finite initialization error and extended expectations. -/
theorem minOneMaxSource_initializedQueryIndex_eventual_meanLower
    (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, ∀ hp0 : 0 < p,
      p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) → ∀ hp1 : p ≤ 1,
      let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8
      let delta := p * (1 - p) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
        ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8)) *
          ENNReal.ofReal (M / delta) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0.le hp1 m := by
  have hEnvelope : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps)) atTop (nhds (0 : ℝ)) := by
    have heq : (-(2 / 3 : ℝ) - eps) = -((2 / 3 : ℝ) + eps) := by ring
    rw [heq]
    have hpos : 0 < (2 / 3 : ℝ) + eps := by linarith
    have hpow := (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, mul_zero] using hpow.const_mul C
  have hRate : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) < (1 / 2 : ℝ) :=
    hEnvelope.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [minOneMaxSource_uniformInitialization_eventual_runtimeLower C eps hC heps,
    hRate] with n havg hRateN
  intro p hp0 hsrc hp1
  dsimp only
  intro π z m
  have hpHalf : p ≤ 1 / 2 := hsrc.trans hRateN.le
  exact (havg p hp0 hsrc m).trans
    (uniformHistoryQueryIndex_lintegral_ge_uniformBestRuntime π z hp0.le hpHalf hp1 m)


private theorem historyAvoidance_nonneg {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (t : ℕ) {m : ℕ} (h : Fin (m + 1) → BitString n), 0 ≤ historyMutationAvoidance π p t h := by
  intro t
  induction t with
  | zero => intro m h; unfold historyMutationAvoidance; split <;> norm_num
  | succ t ih =>
    intro m h
    rw [historyMutationAvoidance]
    split
    · exact Finset.sum_nonneg (fun y _ => mul_nonneg
        ((historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 h).1 y) (ih (Fin.snoc h y)))
    · exact le_refl 0

private theorem historyAvoidance_linear_lower {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℝ) (ha : 0 ≤ b)
    (hrow : ∀ {j : ℕ} (h : Fin (j + 1) → BitString n),
      historyMutationOffspringWeight π p h (allZeros n) ≤ b) :
    ∀ (t : ℕ) {m : ℕ} (h : Fin (m + 1) → BitString n),
      (if 0 < oneCount (h (historyMinimumCountIndex h)) then (1 : ℝ) else 0) -
        (t : ℝ) * b ≤ historyMutationAvoidance π p t h := by
  classical
  intro t
  induction t with
  | zero => intro m h; simp [historyMutationAvoidance]
  | succ t ih =>
    intro m h
    by_cases hg : 0 < oneCount (h (historyMinimumCountIndex h))
    · rw [if_pos hg, historyMutationAvoidance, if_pos hg]
      let w := historyMutationOffspringWeight π p h
      have hw := historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 h
      have hg' (y : BitString n) :
          (if 0 < oneCount ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n)
            (historyMinimumCountIndex (Fin.snoc h y))) then (1 : ℝ) else 0) =
            if y = allZeros n then 0 else 1 := by
        rw [historyMinimumCount_snoc]
        by_cases hy : y = allZeros n
        · subst y; simp
        · have hypos : 0 < oneCount y := by
            have hne : oneCount y ≠ 0 := fun hz => hy ((oneCount_zero_iff_point y).1 hz)
            omega
          simp [hg, hypos, hy]
      have hs : (∑ y, w y * (if y = allZeros n then (0 : ℝ) else 1)) = 1 - w (allZeros n) := by
        calc
          _ = ∑ y, (w y - if y = allZeros n then w y else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = allZeros n <;> simp [hy]
          _ = _ := by rw [Finset.sum_sub_distrib]; simp [w, hw.2]
      have hsum : (∑ y, w y * ((if y = allZeros n then (0 : ℝ) else 1) - (t : ℝ) * b)) =
          1 - w (allZeros n) - (t : ℝ) * b := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
        simp [w, hw.2]
      have hle : (∑ y, w y * ((if y = allZeros n then (0 : ℝ) else 1) - (t : ℝ) * b)) ≤
          ∑ y, w y * historyMutationAvoidance π p t (Fin.snoc h y) := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hw.1 y)
        simpa only [hg' y] using ih (Fin.snoc h y)
      have hz : w (allZeros n) ≤ b :=
        hrow h
      rw [hsum] at hle
      simp only [Nat.cast_add, Nat.cast_one]
      dsimp only [w] at hle hz ⊢
      nlinarith
    · rw [if_neg hg, historyMutationAvoidance, if_neg hg]
      have ht : 0 ≤ ((t + 1 : ℕ) : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) ha
      linarith

private theorem uniformInitialization_zero_finite_avoidance_lower
    {n : ℕ} (π : MutationHistoryParentPolicy n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : ℝ) (hb0 : 0 ≤ b)
    (hrow : ∀ {j : ℕ} (h : Fin (j + 1) → BitString n),
      historyMutationOffspringWeight π p h (allZeros n) ≤ b)
    (m t : ℕ) :
    ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (t : ℝ) * b) ≤
      uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
        (historyMutationAvoidanceEvent n (m + t)) := by
  classical
  let H := Fin (m + 1) → BitString n
  let K : ℝ := Fintype.card H
  let G : H → ℝ := fun h => if 0 < oneCount (h (historyMinimumCountIndex h)) then 1 else 0
  let B : H → ℝ := fun h => if oneCount (h (historyMinimumCountIndex h)) = 0 then 1 else 0
  let a : ℝ := b
  let ρ := π
  let F : H → ℝ := fun h => historyMutationAvoidance ρ p t h
  have hK : 0 < K := by
    dsimp only [K]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  have hcoord (j : Fin (m + 1)) :
      (∑ h : H, if h j = allZeros n then (1 : ℝ) else 0) / K = 1 / (2 : ℝ) ^ n := by
    dsimp only [K, H]
    rw [uniformTuple_coordinate_mean j (fun x : BitString n => if x = allZeros n then (1 : ℝ) else 0)]
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hbpoint (h : H) : B h ≤ ∑ j : Fin (m + 1), if h j = allZeros n then (1 : ℝ) else 0 := by
    dsimp only [B]
    split_ifs with hh
    · have hz := (oneCount_zero_iff_point (h (historyMinimumCountIndex h))).1 hh
      have hs := Finset.single_le_sum
        (f := fun j : Fin (m + 1) => if h j = allZeros n then (1 : ℝ) else 0)
        (fun j _ => by positivity) (Finset.mem_univ (historyMinimumCountIndex h))
      simpa only [if_pos hz] using hs
    · exact Finset.sum_nonneg (fun j _ => by positivity)
  have hbad : (∑ h : H, B h) / K ≤ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    calc
      _ ≤ (∑ h : H, ∑ j : Fin (m + 1), if h j = allZeros n then (1 : ℝ) else 0) / K :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h _ => hbpoint h)) hK.le
      _ = ∑ j : Fin (m + 1), (∑ h : H, if h j = allZeros n then (1 : ℝ) else 0) / K := by
        rw [Finset.sum_comm, Finset.sum_div]
      _ = _ := by
        simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hGB : (∑ h : H, G h) + (∑ h : H, B h) = K := by
    rw [← Finset.sum_add_distrib]
    have hpoint (h : H) : G h + B h = 1 := by
      dsimp only [G, B]
      by_cases hz : oneCount (h (historyMinimumCountIndex h)) = 0
      · simp [hz]
      · have hp : 0 < oneCount (h (historyMinimumCountIndex h)) := by omega
        simp [hz, hp]
    simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  have hmeans : (∑ h : H, G h) / K + (∑ h : H, B h) / K = 1 := by
    rw [← add_div, hGB, div_self hK.ne']
  have hgood : 1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (∑ h : H, G h) / K := by linarith
  have hs : (∑ h : H, (G h - (t : ℝ) * a)) ≤ ∑ h : H, F h :=
    Finset.sum_le_sum (fun h _ => historyAvoidance_linear_lower ρ hp0 hp1 b hb0 hrow t h)
  have hsub : (∑ h : H, (G h - (t : ℝ) * a)) / K = (∑ h : H, G h) / K - (t : ℝ) * a := by
    rw [Finset.sum_sub_distrib, sub_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ h : H, G h) / K - (K * ((t : ℝ) * a)) / K = _
    field_simp [hK.ne']
  have hmean : 1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (t : ℝ) * a ≤ (∑ h : H, F h) / K := by
    have hh := div_le_div_of_nonneg_right hs hK.le
    rw [hsub] at hh
    linarith
  have hF : ∀ h : H, 0 ≤ F h := fun h => historyAvoidance_nonneg ρ hp0 hp1 t h
  have hactual : uniformHistoryMutationTrajectoryMeasure ρ hp0 hp1 m
        (historyMutationAvoidanceEvent n (m + t)) = ENNReal.ofReal ((∑ h : H, F h) / K) := by
    simp only [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
      Measure.finsetSum_apply, smul_eq_mul, historyMutationTrajectoryMeasure_avoidance]
    rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_sum_of_nonneg (fun h _ => hF h)]
    simp only [K, ENNReal.ofReal_natCast, div_eq_mul_inv]
    change (Fintype.card H : ENNReal)⁻¹ * (∑ h : H, ENNReal.ofReal (F h)) =
      (∑ h : H, ENNReal.ofReal (F h)) * (Fintype.card H : ENNReal)⁻¹
    exact mul_comm _ _
  calc
    _ ≤ ENNReal.ofReal ((∑ h : H, F h) / K) := ENNReal.ofReal_le_ofReal hmean
    _ = uniformHistoryMutationTrajectoryMeasure ρ hp0 hp1 m
        (historyMutationAvoidanceEvent n (m + t)) := hactual.symm

/-- Actual finite query avoidance after iid uniform initialization, for every
history-parent policy and target. The horizon m+t includes m+1 initial queries
and t further mutations; initialization hits and repeated samples are retained. -/
theorem mutationBased_uniformInitialization_finite_avoidance_lower
    {n : ℕ} (π : MutationHistoryParentPolicy n) (z : BitString n)
    {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m t : ℕ) :
    ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (t : ℝ) * (1 - p) ^ n) ≤
      uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
        (historyMutationTargetAvoidanceEvent z (m + t)) := by
  exact (uniformInitialization_zero_finite_avoidance_lower
    (minimumCountHistoryPolicy n) hp0 hp1 ((1 - p) ^ n)
    (pow_nonneg (by linarith) _)
    (fun h => historyMutationOffspringWeight_target_le
      (minimumCountHistoryPolicy n) hp0 hpHalf h (allZeros n)) m t).trans
    (uniformHistoryMutationTrajectory_arbitraryTarget_comparison π z hp0 hpHalf hp1 m (m + t))



private theorem finiteAvoidance_queryMean_lower {n : ℕ}
    (π : MutationHistoryParentPolicy n) (z : BitString n) {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m t : ℕ) :
    ENNReal.ofReal ((t : ℝ) * (1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (t : ℝ) * (1 - p) ^ n)) ≤
      ∫⁻ path : ℕ → BitString n,
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  let μ := uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
  let T : (ℕ → BitString n) → ENNReal := fun path =>
    transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  have hsub : historyMutationTargetAvoidanceEvent z (m + t) ⊆ {path | (t : ENNReal) ≤ T path} := by
    intro path hp
    have ht : ((m + t : ℕ) : ENNReal) < T path := by
      change path ∈ {path | ((m + t : ℕ) : ENNReal) < T path}
      rw [historyQueryIndex_tail z (m + t)]
      exact hp
    have hmt : (t : ENNReal) ≤ ((m + t : ℕ) : ENNReal) := by exact_mod_cast (Nat.le_add_left t m)
    exact hmt.trans ht.le
  have hmean := mul_meas_ge_le_lintegral (μ := μ) (measurable_historyMutationTargetQueryIndex z) (t : ENNReal)
  have hbound := mutationBased_uniformInitialization_finite_avoidance_lower π z hp0 hpHalf hp1 m t
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg t), ENNReal.ofReal_natCast]
  exact (mul_le_mul_right hbound (t : ENNReal)).trans
    ((mul_le_mul_right (measure_mono hsub) (t : ENNReal)).trans hmean)


private theorem cubic_exp_root_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ))))
      atTop (nhds (0 : ℝ)) := by
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hid (n : ℕ) : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (12 : ℝ) = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12 : ℝ) 1 (by norm_num)).comp hroot
  simpa only [Function.comp_def, neg_one_mul, hid] using hh

/-- Uniform actual cubic mean lower bound in the large-rate branch. The cutoff
precedes every mutation rate, history policy, target and polynomial initial
sample count. This is sufficient for C6.6, without asserting the full T6.3 tail. -/
theorem mutationBased_largeRate_eventual_queryMeanLower (B : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, ∀ hp0 : 0 ≤ p, p ≤ 1 / 2 → ∀ hp1 : p ≤ 1,
      (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ p →
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
        ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
        ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ≤
          ∫⁻ path : ℕ → BitString n,
            transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
              ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  have hid (n : ℕ) : Real.exp (-Real.log 2 * (n : ℝ)) = 1 / (2 : ℝ) ^ n := by
    rw [show -Real.log 2 * (n : ℝ) = -((n : ℝ) * Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hinit : Tendsto (fun n : ℕ => B * (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
      (Real.log 2) (Real.log_pos (by norm_num))).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have hh' := hh.const_mul B
    simpa only [Function.comp_def, Real.rpow_natCast, hid, mul_zero, one_mul, div_eq_mul_inv, mul_assoc] using hh'
  have herror : ∀ᶠ n : ℕ in atTop,
      B * (n : ℝ) ^ k / (2 : ℝ) ^ n + (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ))) < 1 / 2 := by
    have hh := hinit.add cubic_exp_root_tendsto
    exact hh.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1 / 2))
  filter_upwards [herror, eventually_ge_atTop (1 : ℕ)] with n herr hn
  intro p hp0 hpHalf hp1 hcut π z m hm
  let N : ℝ := n
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < n by omega)
  have hprod : N * N ^ (-(3 / 4 : ℝ)) = N ^ (1 / 4 : ℝ) := by
    calc
      _ = N ^ (1 : ℝ) * N ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = N ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hN]; norm_num
  have hNp : N ^ (1 / 4 : ℝ) ≤ N * p := by
    have hh := mul_le_mul_of_nonneg_left hcut hN.le
    change N * N ^ (-(3 / 4 : ℝ)) ≤ N * p at hh
    rw [hprod] at hh
    exact hh
  have hbase : 1 - p ≤ Real.exp (-p) := by
    have hh := Real.add_one_le_exp (-p)
    linarith only [hh]
  have hqpow : (1 - p) ^ n ≤ Real.exp (-(N ^ (1 / 4 : ℝ))) := by
    calc
      _ ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p) hbase n
      _ = Real.exp (-(N * p)) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [N]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hNp)
  have hbad : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + N ^ 3 * (1 - p) ^ n ≤ 1 / 2 := by
    calc
      _ ≤ B * N ^ k / (2 : ℝ) ^ n + N ^ 3 * Real.exp (-(N ^ (1 / 4 : ℝ))) :=
        add_le_add (div_le_div_of_nonneg_right hm (by positivity))
          (mul_le_mul_of_nonneg_left hqpow (by positivity))
      _ ≤ _ := herr.le
  have hcoef : N ^ 3 / 2 ≤ N ^ 3 * (1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - N ^ 3 * (1 - p) ^ n) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℝ) ≤ 1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - N ^ 3 * (1 - p) ^ n by linarith only [hbad])
      (show 0 ≤ N ^ 3 by positivity)
    nlinarith only [hh]
  have hb := finiteAvoidance_queryMean_lower π z hp0 hpHalf hp1 m (n ^ 3)
  simp only [Nat.cast_pow] at hb
  exact (ENNReal.ofReal_le_ofReal hcoef).trans hb


/-- Source T6.3's stretched-exponential probability bound on the actual first
optimal-query index, uniform over rates, history-parent policies, unique targets
and polynomial iid initialization. Both source base-two constants are positive. -/
theorem mutationBased_largeRate_eventual_queryTailLower
    (c eps B : ℝ) (k : ℕ) (hc : 0 < c) (heps : 0 < eps) :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, ∀ hp0 : 0 ≤ p,
        p ≤ 1 / 2 → ∀ hp1 : p ≤ 1, c * (n : ℝ) ^ (eps - 1) ≤ p →
        ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
          ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
          ENNReal.ofReal (1 - (2 : ℝ) ^ (-(alpha * (n : ℝ) ^ eps))) ≤
            uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
              (runtimeTailEvent (fun path : ℕ → BitString n =>
                transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path)
                (ENNReal.ofReal ((2 : ℝ) ^ (alpha * (n : ℝ) ^ eps)))) := by
  let a : ℝ := min c (c * Real.log 2) / 8
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := div_pos (lt_min hc (mul_pos hc hlog2)) (by norm_num)
  have hac : 8 * a ≤ c := by
    have hh := min_le_left c (c * Real.log 2)
    dsimp only [a]
    linarith only [hh]
  have hal : 8 * a ≤ c * Real.log 2 := by
    have hh := min_le_right c (c * Real.log 2)
    dsimp only [a]
    linarith only [hh]
  let alpha : ℝ := a / Real.log 2
  have halpha : 0 < alpha := div_pos ha hlog2
  have hpow (x : ℝ) : (2 : ℝ) ^ (alpha * x) = Real.exp (a * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [alpha]
    field_simp [hlog2.ne']
  have hpowNeg (x : ℝ) : (2 : ℝ) ^ (-(alpha * x)) = Real.exp (-a * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [alpha]
    field_simp [hlog2.ne']
  refine ⟨alpha, halpha, ?_⟩
  have hX : Tendsto (fun n : ℕ => (n : ℝ) ^ eps) atTop atTop :=
    (tendsto_rpow_atTop heps).comp tendsto_natCast_atTop_atTop
  have hpoly : ∀ᶠ n : ℕ in atTop,
      B * (n : ℝ) ^ k * Real.exp (-Real.log 2 * (n : ℝ) / 2) ≤ 1 := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
      (Real.log 2 / 2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have hh' : Tendsto (fun n : ℕ => B * (n : ℝ) ^ k * Real.exp (-Real.log 2 * (n : ℝ) / 2))
        atTop (nhds (0 : ℝ)) := by
      have he (n : ℕ) : -(Real.log 2 / 2) * (n : ℝ) = -Real.log 2 * (n : ℝ) / 2 := by ring
      simpa only [Function.comp_def, Real.rpow_natCast, he, mul_zero, mul_assoc] using hh.const_mul B
    exact (hh'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  have hAbsorb : ∀ᶠ n : ℕ in atTop, Real.log 3 ≤ 6 * a * (n : ℝ) ^ eps := by
    filter_upwards [hX.eventually (eventually_ge_atTop (Real.log 3 / (6 * a)))] with n hn
    have hh := (div_le_iff₀ (show 0 < 6 * a by positivity)).1 hn
    nlinarith only [hh]
  filter_upwards [hpoly, hAbsorb, eventually_ge_atTop (1 : ℕ)] with n hpn habs hn
  intro p hp0 hpHalf hp1 hrate π z m hm
  let N : ℝ := n
  let X : ℝ := N ^ eps
  let t : ℕ := ⌈Real.exp (a * X)⌉₊
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < n by omega)
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN.le _
  have hrateN : c * X ≤ N * p := by
    have hprod : N * N ^ (eps - 1) = X := by
      dsimp only [X]
      calc
        _ = N ^ (1 : ℝ) * N ^ (eps - 1) := by rw [Real.rpow_one]
        _ = N ^ eps := by rw [← Real.rpow_add hN]; congr 1; ring
    calc
      c * X = c * (N * N ^ (eps - 1)) := by rw [hprod]
      _ = N * (c * N ^ (eps - 1)) := by ring
      _ ≤ N * p := mul_le_mul_of_nonneg_left hrate hN.le
  have hfeas : c * X ≤ N / 2 := hrateN.trans (by
    have hh := mul_le_mul_of_nonneg_left hpHalf hN.le
    linarith only [hh])
  have hden : Real.exp (-Real.log 2 * N) = 1 / (2 : ℝ) ^ n := by
    rw [show -Real.log 2 * N = -((n : ℝ) * Real.log 2) by dsimp only [N]; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hsplit : Real.exp (-Real.log 2 * N) =
      Real.exp (-Real.log 2 * N / 2) * Real.exp (-Real.log 2 * N / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hinit : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-8 * a * X) := by
    calc
      _ ≤ B * N ^ k / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hm (by positivity)
      _ = (B * N ^ k * Real.exp (-Real.log 2 * N / 2)) * Real.exp (-Real.log 2 * N / 2) := by
        calc
          _ = B * N ^ k * Real.exp (-Real.log 2 * N) := by rw [hden]; ring
          _ = _ := by rw [hsplit]; ring
      _ ≤ Real.exp (-Real.log 2 * N / 2) := by
        have hh := mul_le_mul_of_nonneg_right hpn (Real.exp_pos (-Real.log 2 * N / 2)).le
        simpa only [one_mul] using hh
      _ ≤ Real.exp (-c * Real.log 2 * X) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hfeas hlog2.le
        nlinarith only [hh]
      _ ≤ Real.exp (-8 * a * X) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right hal hX0
        nlinarith only [hh]
  have hbit : 1 - p ≤ Real.exp (-p) := by
    have hh := Real.add_one_le_exp (-p)
    linarith only [hh]
  have hqpow : (1 - p) ^ n ≤ Real.exp (-c * X) := by
    calc
      _ ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p) hbit n
      _ = Real.exp (-(N * p)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [N]; ring
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith only [hrateN]
  have hH1 : (1 : ℝ) ≤ Real.exp (a * X) := by
    have hh := Real.add_one_le_exp (a * X)
    have hx := mul_nonneg ha.le hX0
    linarith only [hh, hx]
  have hceil : (t : ℝ) < Real.exp (a * X) + 1 := Nat.ceil_lt_add_one (Real.exp_pos (a * X)).le
  have ht2 : (t : ℝ) ≤ 2 * Real.exp (a * X) := by linarith only [hceil, hH1]
  have hmut : (t : ℝ) * (1 - p) ^ n ≤ 2 * Real.exp (-7 * a * X) := by
    calc
      _ ≤ (2 * Real.exp (a * X)) * Real.exp (-c * X) :=
        mul_le_mul ht2 hqpow (pow_nonneg (by linarith) _) (by positivity)
      _ = 2 * Real.exp ((a - c) * X) := by
        rw [mul_assoc]
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right hac hX0
        nlinarith only [hh]
  have h3 : (3 : ℝ) ≤ Real.exp (6 * a * X) := by
    calc
      _ = Real.exp (Real.log 3) := (Real.exp_log (by norm_num : (0 : ℝ) < 3)).symm
      _ ≤ _ := Real.exp_le_exp.mpr habs
  have herr : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + (t : ℝ) * (1 - p) ^ n ≤ Real.exp (-a * X) := by
    calc
      _ ≤ Real.exp (-8 * a * X) + 2 * Real.exp (-7 * a * X) := add_le_add hinit hmut
      _ ≤ 3 * Real.exp (-7 * a * X) := by
        have hh : Real.exp (-8 * a * X) ≤ Real.exp (-7 * a * X) := by
          apply Real.exp_le_exp.mpr
          have hx := mul_nonneg ha.le hX0
          nlinarith only [hx]
        linarith only [hh]
      _ ≤ Real.exp (6 * a * X) * Real.exp (-7 * a * X) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-a * X) := by rw [← Real.exp_add]; congr 1; ring
  have hscalar : 1 - Real.exp (-a * X) ≤
      1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (t : ℝ) * (1 - p) ^ n := by linarith only [herr]
  let T : (ℕ → BitString n) → ENNReal := fun path =>
    transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  have hsub : historyMutationTargetAvoidanceEvent z (m + t) ⊆
      runtimeTailEvent T (ENNReal.ofReal (Real.exp (a * X))) := by
    intro path hp
    have ht : ((m + t : ℕ) : ENNReal) < T path := by
      change path ∈ {path | ((m + t : ℕ) : ENNReal) < T path}
      rw [historyQueryIndex_tail z (m + t)]
      exact hp
    have hH : ENNReal.ofReal (Real.exp (a * X)) ≤ (t : ENNReal) :=
      ENNReal.ofReal_le_natCast.mpr (Nat.le_ceil (Real.exp (a * X)))
    have hmt : (t : ENNReal) ≤ ((m + t : ℕ) : ENNReal) := by exact_mod_cast Nat.le_add_left t m
    exact lt_of_le_of_lt (hH.trans hmt) ht
  change ENNReal.ofReal (1 - (2 : ℝ) ^ (-(alpha * X))) ≤
    uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
      (runtimeTailEvent T (ENNReal.ofReal ((2 : ℝ) ^ (alpha * X))))
  rw [hpowNeg X, hpow X]
  exact (ENNReal.ofReal_le_ofReal hscalar).trans
    ((mutationBased_uniformInitialization_finite_avoidance_lower π z hp0 hpHalf hp1 m t).trans
      (measure_mono hsub))


private theorem rawMutation_targetWeight_le_max {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x z : BitString n) :
    pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) z ≤ max p (1 - p) ^ n := by
  classical
  let targetMask : MutationMask n := Finset.univ.filter (fun i => x i ≠ z i)
  have hflip (M : MutationMask n) (i : Fin n) :
      i ∈ M ↔ x i ≠ mutateWithMask x M i := by
    by_cases hi : i ∈ M
    · cases hx : x i <;> simp [mutateWithMask, hi, hx]
    · simp [mutateWithMask, hi]
  have htarget : mutateWithMask x targetMask = z := by
    funext i
    by_cases heq : x i = z i
    · simp [mutateWithMask, targetMask, heq]
    · cases hx : x i <;> cases hz : z i <;> simp_all [mutateWithMask, targetMask]
  have hiff (M : MutationMask n) : mutateWithMask x M = z ↔ M = targetMask := by
    constructor
    · intro he
      ext i
      rw [hflip, he]
      simp [targetMask]
    · rintro rfl
      exact htarget
  have hcard : targetMask.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ targetMask)
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  simp only [pushforwardWeight, hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold mutationMaskWeight
  calc
    _ ≤ max p (1 - p) ^ targetMask.card * max p (1 - p) ^ (n - targetMask.card) :=
      mul_le_mul (pow_le_pow_left₀ hp0 (le_max_left _ _) _)
        (pow_le_pow_left₀ hq (le_max_right _ _) _) (pow_nonneg hq _) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hcard]

private theorem historyOffspring_zero_le_max {n m : ℕ} {p : ℝ}
    (π : MutationHistoryParentPolicy n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) :
    historyMutationOffspringWeight π p h (allZeros n) ≤ max p (1 - p) ^ n := by
  classical
  have hraw (x : BitString n) := rawMutation_targetWeight_le_max hp0 hp1 x (allZeros n)
  unfold historyMutationOffspringWeight
  calc
    _ ≤ ∑ i : Fin (m + 1), π.weight h i * max p (1 - p) ^ n :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hraw (h i)) (π.nonneg h i))
    _ = _ := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]

private theorem uniformHistory_target_xor {n : ℕ}
    (π : MutationHistoryParentPolicy n) (z : BitString n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m N : ℕ) :
    uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m (historyMutationTargetAvoidanceEvent z N) =
      uniformHistoryMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1 m
        (historyMutationAvoidanceEvent n N) := by
  classical
  have hinv (x : BitString n) : bitStringXor z (bitStringXor z x) = x := by
    funext i
    change Bool.xor (z i) (Bool.xor (z i) (x i)) = x i
    cases z i <;> cases x i <;> rfl
  let e : (Fin (m + 1) → BitString n) ≃ (Fin (m + 1) → BitString n) :=
    { toFun := fun h j => bitStringXor z (h j)
      invFun := fun h j => bitStringXor z (h j)
      left_inv := by intro h; funext j; exact hinv (h j)
      right_inv := by intro h; funext j; exact hinv (h j) }
  simp only [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul]
  apply congrArg (fun r : ENNReal => (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ * r)
  refine Fintype.sum_equiv e _ _ ?_
  intro h
  exact historyMutationTrajectory_avoidance_xor π z hp0 hp1 h N

/-- Genuine arbitrary-target finite query avoidance for every admissible rate,
including high rates; no half-rate comparison or row-bound premise is required. -/
theorem historyMutation_uniformInitialization_finite_avoidance_lower
    {n : ℕ} (π : MutationHistoryParentPolicy n) (z : BitString n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m t : ℕ) :
    ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n -
      (t : ℝ) * max p (1 - p) ^ n) ≤
      uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
        (historyMutationTargetAvoidanceEvent z (m + t)) := by
  rw [uniformHistory_target_xor π z hp0 hp1 m (m + t)]
  exact uniformInitialization_zero_finite_avoidance_lower
    (xorHistoryMutationPolicy z π) hp0 hp1 (max p (1 - p) ^ n)
    (pow_nonneg (le_trans hp0 (le_max_left _ _)) _)
    (fun h => historyOffspring_zero_le_max (xorHistoryMutationPolicy z π) hp0 hp1 h) m t

/-- Uniform exponential actual query-index mean for moderate mutation rates,
including the high-rate T6.4 branch up to three quarters. -/
theorem historyMutation_moderateRate_eventual_queryMeanLower (B : ℝ) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      ∀ p : ℝ, ∀ hp0 : 0 ≤ p, 1 / 4 ≤ p → p ≤ 3 / 4 → ∀ hp1 : p ≤ 1,
      ∀ (π : MutationHistoryParentPolicy n) (z : BitString n) (m : ℕ),
        ((m + 1 : ℕ) : ℝ) ≤ B * (n : ℝ) ^ k →
        ENNReal.ofReal (Real.exp (a * (n : ℝ)) / 2) ≤
          ∫⁻ path : ℕ → BitString n,
            transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
              ∂uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m := by
  let a : ℝ := -Real.log (3 / 4 : ℝ) / 2
  have ha : 0 < a := by
    have hh := Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    dsimp only [a]
    linarith only [hh]
  refine ⟨a, ha, ?_⟩
  have hid (n : ℕ) : Real.exp (-Real.log 2 * (n : ℝ)) = 1 / (2 : ℝ) ^ n := by
    rw [show -Real.log 2 * (n : ℝ) = -((n : ℝ) * Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hinit : Tendsto (fun n : ℕ => B * (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
      (Real.log 2) (Real.log_pos (by norm_num))).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, Real.rpow_natCast, hid, mul_zero, one_mul, div_eq_mul_inv, mul_assoc]
      using hh.const_mul B
  have hdec : Tendsto (fun n : ℕ => 2 * Real.exp (-a * (n : ℝ))) atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) a ha).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, Real.rpow_zero, one_mul, mul_zero] using hh.const_mul 2
  have herr : ∀ᶠ n : ℕ in atTop,
      B * (n : ℝ) ^ k / (2 : ℝ) ^ n + 2 * Real.exp (-a * (n : ℝ)) < 1 / 2 := by
    have hh : Tendsto (fun n : ℕ => B * (n : ℝ) ^ k / (2 : ℝ) ^ n +
        2 * Real.exp (-a * (n : ℝ))) atTop (nhds (0 : ℝ)) := by
      simpa only [zero_add] using hinit.add hdec
    exact hh.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [herr] with n hn
  intro p hp0 hpLow hpHigh hp1 π z m hm
  let t : ℕ := ⌈Real.exp (a * (n : ℝ))⌉₊
  have hmax : max p (1 - p) ≤ 3 / 4 := max_le hpHigh (by linarith only [hpLow])
  have hceil : (t : ℝ) ≤ 2 * Real.exp (a * (n : ℝ)) := by
    have ht := Nat.ceil_lt_add_one (Real.exp_pos (a * (n : ℝ))).le
    have h1 : 1 ≤ Real.exp (a * (n : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
    dsimp only [t]
    linarith only [ht, h1]
  have hpow : (3 / 4 : ℝ) ^ n = Real.exp (-2 * a * (n : ℝ)) := by
    calc
      _ = Real.exp ((n : ℝ) * Real.log (3 / 4 : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
      _ = _ := by congr 1; dsimp only [a]; ring
  have hmut : (t : ℝ) * max p (1 - p) ^ n ≤ 2 * Real.exp (-a * (n : ℝ)) := by
    calc
      _ ≤ (2 * Real.exp (a * (n : ℝ))) * (3 / 4 : ℝ) ^ n :=
        mul_le_mul hceil (pow_le_pow_left₀ (le_trans hp0 (le_max_left _ _)) hmax n)
          (by positivity) (by positivity)
      _ = _ := by
        rw [hpow, mul_assoc, ← Real.exp_add]
        have he : a * (n : ℝ) + -2 * a * (n : ℝ) = -a * (n : ℝ) := by ring
        rw [he]
  have hbad : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + (t : ℝ) * max p (1 - p) ^ n ≤ 1 / 2 := by
    exact (add_le_add (div_le_div_of_nonneg_right hm (by positivity)) hmut).trans hn.le
  let μ := uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
  let T : (ℕ → BitString n) → ENNReal := fun path =>
    transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  have htail : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ (historyMutationTargetAvoidanceEvent z (m + t)) := by
    exact (ENNReal.ofReal_le_ofReal (by linarith only [hbad])).trans
      (historyMutation_uniformInitialization_finite_avoidance_lower π z hp0 hp1 m t)
  have hsub : historyMutationTargetAvoidanceEvent z (m + t) ⊆
      {path | ENNReal.ofReal (Real.exp (a * (n : ℝ))) ≤ T path} := by
    intro path hp
    have ht : ((m + t : ℕ) : ENNReal) < T path := by
      change path ∈ {path | ((m + t : ℕ) : ENNReal) < T path}
      rw [historyQueryIndex_tail z (m + t)]
      exact hp
    have hH : ENNReal.ofReal (Real.exp (a * (n : ℝ))) ≤ (t : ENNReal) :=
      ENNReal.ofReal_le_natCast.mpr (Nat.le_ceil (Real.exp (a * (n : ℝ))))
    have hmt : (t : ENNReal) ≤ ((m + t : ℕ) : ENNReal) := by exact_mod_cast Nat.le_add_left t m
    exact (hH.trans hmt).trans ht.le
  have hmean := mul_meas_ge_le_lintegral (μ := μ) (measurable_historyMutationTargetQueryIndex z)
    (ENNReal.ofReal (Real.exp (a * (n : ℝ))))
  have hmul := mul_le_mul_right (htail.trans (measure_mono hsub))
    (ENNReal.ofReal (Real.exp (a * (n : ℝ))))
  have heq : ENNReal.ofReal (Real.exp (a * (n : ℝ)) / 2) =
      ENNReal.ofReal (Real.exp (a * (n : ℝ))) * ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    ring
  rw [heq]
  exact hmul.trans hmean


private theorem selected_targetWeight_le_raw {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (fitness : BitString n → ℝ)
    (x z : BitString n) (hx : x ≠ z) :
    onePlusOneTransition p fitness x z ≤
      pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) z := by
  classical
  have himp (M : MutationMask n) :
      selectedAfterMask fitness x M = z → mutateWithMask x M = z := by
    intro hs
    by_cases ha : fitness x ≤ fitness (mutateWithMask x M)
    · simpa only [selectedAfterMask, elitistSelect, if_pos ha] using hs
    · have hh : x = z := by simpa only [selectedAfterMask, elitistSelect, if_neg ha] using hs
      exact (hx hh).elim
  unfold onePlusOneTransition pushforwardWeight
  apply Finset.sum_le_sum
  intro M _
  by_cases hs : selectedAfterMask fitness x M = z
  · simp only [if_pos hs, if_pos (himp M hs), le_refl]
  · rw [if_neg hs]
    by_cases hr : mutateWithMask x M = z
    · simpa only [if_pos hr] using mutationMaskWeight_nonneg hp0 hp1 M
    · simp [hr]

/-- Actual uniform-start selected-algorithm mean lower bound on the moderate
rate interval, for any fitness and fixed target; no history embedding is assumed. -/
theorem onePlusOne_moderateRate_uniformRuntimeMean_lower {n : ℕ} {p : ℝ}
    (hpLow : 1 / 4 ≤ p) (hpHigh : p ≤ 3 / 4)
    (fitness : BitString n → ℝ) (z : BitString n) :
    ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ n) / (3 / 4 : ℝ) ^ n) ≤
      ((2 : ENNReal) ^ n)⁻¹ *
        ∑ x : BitString n, runtimeSup (onePlusOneTransition p fitness) ({z} : Set (BitString n)) x := by
  classical
  have hp0 : 0 ≤ p := by linarith only [hpLow]
  have hp1 : p ≤ 1 := by linarith only [hpHigh]
  let d : ℝ := (3 / 4 : ℝ) ^ n
  let V : BitString n → ℝ := fun y => if y = z then 0 else 1
  have hd : 0 < d := pow_pos (by norm_num : (0 : ℝ) < 3 / 4) n
  have hPz (x : BitString n) (hx : x ≠ z) :
      onePlusOneTransition p fitness x z ≤ d := by
    exact (selected_targetWeight_le_raw hp0 hp1 fitness x z hx).trans
      ((rawMutation_targetWeight_le_max hp0 hp1 x z).trans
        (pow_le_pow_left₀ (hp0.trans (le_max_left _ _))
          (max_le hpHigh (by linarith only [hpLow])) n))
  have hV : ∀ y, 0 ≤ V y := by intro y; dsimp only [V]; split <;> norm_num
  have hzero : ∀ y ∈ ({z} : Set (BitString n)), V y = 0 := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp [V]
  have hstep : ∀ y ∉ ({z} : Set (BitString n)),
      (∑ u, onePlusOneTransition p fitness y u * (V y - V u)) ≤ d := by
    intro y hy
    have hy' : y ≠ z := by simpa using hy
    have hdrop (u : BitString n) : V y - V u = if u = z then (1 : ℝ) else 0 := by
      by_cases hu : u = z <;> simp [V, hy', hu]
    simp_rw [hdrop, mul_ite, mul_one, mul_zero]
    simpa using hPz y hy'
  have hpoint (x : BitString n) : ENNReal.ofReal (V x / d) ≤
      runtimeSup (onePlusOneTransition p fitness) ({z} : Set (BitString n)) x := by
    by_cases hx : x = z
    · subst x; simp [V]
    · convert (proposed_genericFixedTarget_additiveDrift_runtimeLower _
        (onePlusOneTransition_stochastic hp0 hp1 fitness) {z} V hV hzero d hd
        hstep x (by simpa using hx)) using 1
      exact @runtimeSup_congr_target (BitString n) inferInstance
        (onePlusOneTransition p fitness) ({z} : Set (BitString n)) ({z} : Set (BitString n))
        (fun y => Set.decidableSingleton y z)
        (fun y => Classical.propDecidable (y ∈ ({z} : Set (BitString n)))) rfl x
  let K : ℝ := (2 : ℝ) ^ n
  have hK : 0 < K := by dsimp only [K]; positivity
  have hsumV : ∑ x : BitString n, V x = K - 1 := by
    have he (x : BitString n) : V x = 1 - (if x = z then (1 : ℝ) else 0) := by
      by_cases hx : x = z <;> simp [V, hx]
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    simp [K, BitString, Fintype.card_bool, Fintype.card_fin]
  have hsum : ENNReal.ofReal ((K - 1) / d) ≤
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p fitness) ({z} : Set (BitString n)) x := by
    calc
      _ = ENNReal.ofReal (∑ x : BitString n, V x / d) := by rw [← Finset.sum_div, hsumV]
      _ = ∑ x : BitString n, ENNReal.ofReal (V x / d) :=
        ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hV x) hd.le)
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hpoint x)
  have heq : ENNReal.ofReal ((1 - 1 / K) / d) =
      ((2 : ENNReal) ^ n)⁻¹ * ENNReal.ofReal ((K - 1) / d) := by
    have he : (1 - 1 / K) / d = ((K - 1) / d) / K := by field_simp
    rw [he, ENNReal.ofReal_div_of_pos hK]
    have hcast : ENNReal.ofReal K = (2 : ENNReal) ^ n := by simp [K]
    rw [hcast, div_eq_mul_inv, mul_comm]
  change ENNReal.ofReal ((1 - 1 / K) / d) ≤ _
  rw [heq]
  exact mul_le_mul_right hsum (((2 : ENNReal) ^ n)⁻¹)

/-- A genuine positive sorted linear-fitness superlevel forces the stated
number of correct bits; this is the near-one mutation invariant for source T6.4. -/
theorem linearFitness_topPrefix_le_imp_oneCount {n : ℕ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hmono : NonincreasingLinearWeights w)
    (k : ℕ) (hk : k ≤ n) (x : BitString n)
    (hx : (∑ i : Fin n, if i.val < k then w i else 0) ≤ linearFitness w x) :
    k ≤ oneCount x := by
  classical
  by_cases hk0 : k = 0
  · omega
  have hkpos : 0 < k := by omega
  let a : Fin n := ⟨k - 1, by omega⟩
  let b : ℝ := w a
  have hb : 0 < b := hw a
  have hprefix : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
    have he : Finset.univ.filter (fun i : Fin n => i.val < k) =
        (Finset.range k).attachFin (fun m hm => lt_of_lt_of_le (Finset.mem_range.mp hm) hk) := by
      ext i
      simp
    rw [he, Finset.card_attachFin, Finset.card_range]
  have hprefixSum : (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_filter]
    simp [hprefix]
  have hcount : (∑ i : Fin n, bitValueReal (x i)) = (oneCount x : ℝ) := by
    rw [oneCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [bitValue, bitValueReal]
  have hpoint (i : Fin n) : w i * bitValueReal (x i) - (if i.val < k then w i else 0) ≤
      b * (bitValueReal (x i) - (if i.val < k then 1 else 0)) := by
    by_cases hip : i.val < k
    · have hwi : b ≤ w i := hmono i a (by dsimp only [a]; omega)
      cases x i <;> simp [bitValueReal, hip]
      linarith only [hwi]
    · have hwi : w i ≤ b := hmono a i (by dsimp only [a]; omega)
      cases x i <;> simp [bitValueReal, hip]
      linarith only [hwi]
  have hsum : linearFitness w x - (∑ i : Fin n, if i.val < k then w i else 0) ≤
      b * ((oneCount x : ℝ) - (k : ℝ)) := by
    calc
      _ = ∑ i : Fin n, (w i * bitValueReal (x i) - (if i.val < k then w i else 0)) := by
        rw [Finset.sum_sub_distrib]
        rfl
      _ ≤ ∑ i : Fin n, b * (bitValueReal (x i) - (if i.val < k then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcount, hprefixSum]
  by_contra hbad
  have hc : (oneCount x : ℝ) < (k : ℝ) := by exact_mod_cast (show oneCount x < k by omega)
  have hneg := mul_neg_of_pos_of_neg hb (sub_neg.mpr hc)
  linarith only [hsum, hneg, hx]


private theorem rawMutation_allOnes_le_of_count {n k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : BitString n) (hx : k ≤ oneCount x) :
    pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) (allOnes n) ≤ (1 - p) ^ k := by
  classical
  have hiff (M : MutationMask n) :
      mutateWithMask x M = allOnes n ↔ M = (oneCoordinateSet x)ᶜ := by
    constructor
    · intro he
      ext i
      have hi := congrFun he i
      cases hxi : x i <;> by_cases hM : i ∈ M <;>
        simp_all [mutateWithMask, oneCoordinateSet, allOnes, flipBit]
    · rintro rfl
      funext i
      cases hxi : x i <;> simp [mutateWithMask, oneCoordinateSet, hxi, allOnes, flipBit]
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith only [hp0]
  have he : pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) (allOnes n) =
      p ^ (n - oneCount x) * (1 - p) ^ oneCount x := by
    simp [pushforwardWeight, hiff, mutationMaskWeight, Finset.card_compl,
      oneCoordinateSet_card, Nat.sub_sub_self (oneCount_le x)]
  rw [he]
  exact (mul_le_mul (pow_le_one₀ hp0 hp1) (pow_le_pow_of_le_one hq0 hq1 hx)
    (pow_nonneg hq0 _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)

private theorem linearSuperlevel_runtime_lower {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (w : Fin n → ℝ)
    (hw : PositiveLinearWeights w) (hmono : NonincreasingLinearWeights w)
    (k : ℕ) (hk : k ≤ n) (x : BitString n)
    (hx : (∑ i : Fin n, if i.val < k then w i else 0) ≤ linearFitness w x)
    (hxopt : x ≠ allOnes n) :
    ENNReal.ofReal (1 / (1 - p) ^ k) ≤
      runtimeSup (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n)) x := by
  classical
  let B : ℝ := ∑ i : Fin n, if i.val < k then w i else 0
  let V : BitString n → ℝ := fun y => if B ≤ linearFitness w y ∧ y ≠ allOnes n then 1 else 0
  let d : ℝ := (1 - p) ^ k
  have hd : 0 < d := pow_pos (sub_pos.mpr hp1) k
  have hV : ∀ y, 0 ≤ V y := by intro y; dsimp only [V]; split <;> norm_num
  have hzero : ∀ y ∈ ({allOnes n} : Set (BitString n)), V y = 0 := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp [V]
  have hsel (y : BitString n) (M : MutationMask n) :
      linearFitness w y ≤ linearFitness w (selectedAfterMask (linearFitness w) y M) := by
    unfold selectedAfterMask elitistSelect
    split_ifs with h
    · exact h
    · exact le_rfl
  have hstep : ∀ y ∉ ({allOnes n} : Set (BitString n)),
      (∑ u, onePlusOneTransition p (linearFitness w) y u * (V y - V u)) ≤ d := by
    intro y hy
    have hyopt : y ≠ allOnes n := by simpa using hy
    by_cases hyB : B ≤ linearFitness w y
    · have hcount := linearFitness_topPrefix_le_imp_oneCount w hw hmono k hk y hyB
      have hdrop (M : MutationMask n) : V y - V (selectedAfterMask (linearFitness w) y M) =
          if selectedAfterMask (linearFitness w) y M = allOnes n then (1 : ℝ) else 0 := by
        have hB := hyB.trans (hsel y M)
        by_cases hopt : selectedAfterMask (linearFitness w) y M = allOnes n <;>
          simp [V, hyB, hyopt, hB, hopt]
      change (∑ u, pushforwardWeight (mutationMaskWeight p)
        (selectedAfterMask (linearFitness w) y) u * (V y - V u)) ≤ d
      rw [pushforwardWeight_expectation]
      calc
        _ = onePlusOneTransition p (linearFitness w) y (allOnes n) := by
          simp_rw [hdrop, mul_ite, mul_one, mul_zero]
          rfl
        _ ≤ pushforwardWeight (mutationMaskWeight p) (mutateWithMask y) (allOnes n) :=
          selected_targetWeight_le_raw hp0 hp1.le (linearFitness w) y (allOnes n) hyopt
        _ ≤ _ := rawMutation_allOnes_le_of_count hp0 hp1.le y hcount
    · have hVy : V y = 0 := by simp [V, hyB]
      have hsum : (∑ u, onePlusOneTransition p (linearFitness w) y u * (V y - V u)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro u _
        apply mul_nonpos_of_nonneg_of_nonpos
        · exact (onePlusOneTransition_stochastic hp0 hp1.le (linearFitness w)).1 y u
        · rw [hVy]; exact sub_nonpos.mpr (hV u)
      exact hsum.trans hd.le
  have hb := proposed_genericFixedTarget_additiveDrift_runtimeLower _
    (onePlusOneTransition_stochastic hp0 hp1.le (linearFitness w)) {allOnes n} V hV hzero d hd
    hstep x (by simpa using hxopt)
  have hvx : V x = 1 := by simp [V, B, hx, hxopt]
  rw [hvx] at hb
  convert hb using 1
  exact @runtimeSup_congr_target (BitString n) inferInstance
    (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n))
    ({allOnes n} : Set (BitString n)) (fun y => Set.decidableSingleton y (allOnes n))
    (fun y => Classical.propDecidable (y ∈ ({allOnes n} : Set (BitString n)))) rfl x

private theorem uniformForcedOnes_nonoptimal_mass {n : ℕ} (S : MutationMask n) :
    (∑ x : BitString n, if (∀ i ∈ S, x i = true) ∧ x ≠ allOnes n then (1 : ℝ) else 0) /
      (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ S.card - 1 / (2 : ℝ) ^ n := by
  classical
  let F : BitString n → ℝ := fun x => if ∀ i ∈ S, x i = true then 1 else 0
  have hmask (M : MutationMask n) :
      (∀ i ∈ S, mutateWithMask (allZeros n) M i = true) ↔ S ⊆ M := by
    constructor
    · intro h i hi
      by_contra hn
      have hh := h i hi
      simp [mutateWithMask, allZeros, hn] at hh
    · intro h i hi
      simp [mutateWithMask, allZeros, h hi]
  have hraw (x : BitString n) : pushforwardWeight (mutationMaskWeight (1 / 2 : ℝ))
      (mutateWithMask (allZeros n)) x = 1 / (2 : ℝ) ^ n :=
    halfMutation_uniformOffspring (allZeros n) x
  have hprefix : (∑ x : BitString n, F x) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ S.card := by
    calc
      _ = ∑ x : BitString n, pushforwardWeight (mutationMaskWeight (1 / 2 : ℝ))
          (mutateWithMask (allZeros n)) x * F x := by
        simp_rw [hraw]
        rw [← Finset.mul_sum]
        ring
      _ = ∑ M : MutationMask n, mutationMaskWeight (1 / 2 : ℝ) M *
          F (mutateWithMask (allZeros n) M) := pushforwardWeight_expectation _ _ _
      _ = ∑ M : MutationMask n, if S ⊆ M then mutationMaskWeight (1 / 2 : ℝ) M else 0 := by
        apply Finset.sum_congr rfl
        intro M _
        dsimp only [F]
        simp only [hmask]
        by_cases hh : S ⊆ M <;> simp [hh]
      _ = (1 / 2 : ℝ) ^ S.card := independentBitMask_forcedFlipMass (1 / 2 : ℝ) S
      _ = _ := by rw [div_pow, one_pow]
  have hpoint (x : BitString n) :
      (if (∀ i ∈ S, x i = true) ∧ x ≠ allOnes n then (1 : ℝ) else 0) =
        F x - (if x = allOnes n then (1 : ℝ) else 0) := by
    by_cases hx : x = allOnes n
    · subst x; simp [F, allOnes]
    · by_cases hf : ∀ i ∈ S, x i = true <;> simp [F, hx, hf]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, sub_div, hprefix]
  simp

/-- Actual uniform-start selected-kernel lower mean obtained from a preserved
weighted superlevel and its exact nonoptimal prefix-cylinder initialization mass. -/
theorem onePlusOne_uniformPrefix_runtimeMean_lower {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (w : Fin n → ℝ)
    (hw : PositiveLinearWeights w) (hmono : NonincreasingLinearWeights w)
    (k : ℕ) (hk : k ≤ n) :
    ENNReal.ofReal ((1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n) / (1 - p) ^ k) ≤
      ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n)) x := by
  classical
  let S : MutationMask n := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hcard : S.card = k := by
    have he : S = (Finset.range k).attachFin
        (fun m hm => lt_of_lt_of_le (Finset.mem_range.mp hm) hk) := by ext i; simp [S]
    rw [he, Finset.card_attachFin, Finset.card_range]
  let G : BitString n → ℝ := fun x => if (∀ i ∈ S, x i = true) ∧ x ≠ allOnes n then 1 else 0
  let d : ℝ := (1 - p) ^ k
  let K : ℝ := (2 : ℝ) ^ n
  have hd : 0 < d := pow_pos (sub_pos.mpr hp1) k
  have hK : 0 < K := by dsimp only [K]; positivity
  have hG : ∀ x, 0 ≤ G x := by intro x; dsimp only [G]; split <;> norm_num
  have hmass : (∑ x : BitString n, G x) / K = 1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n := by
    simpa only [G, K, hcard] using uniformForcedOnes_nonoptimal_mass S
  have hpoint (x : BitString n) : ENNReal.ofReal (G x / d) ≤
      runtimeSup (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n)) x := by
    by_cases hg : (∀ i ∈ S, x i = true) ∧ x ≠ allOnes n
    · have hx : (∑ i : Fin n, if i.val < k then w i else 0) ≤ linearFitness w x := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i.val < k
        · have hxi := hg.1 i (by simp [S, hi])
          simp [hi, hxi, bitValueReal]
        · simp only [if_neg hi]
          exact mul_nonneg (hw i).le (by cases x i <;> simp)
      simpa only [G, if_pos hg] using linearSuperlevel_runtime_lower hp0 hp1 w hw hmono k hk x hx hg.2
    · simp [G, hg]
  have he : (1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n) / d =
      (∑ x : BitString n, G x / d) / K := by
    rw [← Finset.sum_div, div_right_comm, hmass]
  calc
    _ = ENNReal.ofReal ((∑ x : BitString n, G x / d) / K) := congrArg ENNReal.ofReal he
    _ = ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n, ENNReal.ofReal (G x / d) := by
      rw [ENNReal.ofReal_div_of_pos hK,
        ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hG x) hd.le)]
      simp only [K, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum (fun x _ => hpoint x)) _

/-- Uniform explicit exponential source T6.4 counterpart on normalized positive
sorted objectives, combining the moderate and near-one actual Algorithm1 branches. -/
theorem onePlusOne_highRate_uniformRuntimeMean_lower {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hpHalf : 1 / 2 < p) (hp1 : p < 1)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hmono : NonincreasingLinearWeights w) :
    ENNReal.ofReal ((4 / 3 : ℝ) ^ n / 2) ≤
      ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n)) x := by
  have hp0 : 0 ≤ p := by linarith only [hpHalf]
  by_cases hmid : p ≤ 3 / 4
  · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc
        _ = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 1 ≤ n by omega)
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    have hcoef : (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ n := by linarith only [hinv]
    have heq : (4 / 3 : ℝ) ^ n = 1 / (3 / 4 : ℝ) ^ n := by
      rw [show (4 / 3 : ℝ) = 1 / (3 / 4 : ℝ) by norm_num, div_pow, one_pow]
    have hscalar : (4 / 3 : ℝ) ^ n / 2 ≤ (1 - 1 / (2 : ℝ) ^ n) / (3 / 4 : ℝ) ^ n := by
      rw [heq]
      calc
        _ = (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ n := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hcoef (by positivity)
    exact (ENNReal.ofReal_le_ofReal hscalar).trans
      (onePlusOne_moderateRate_uniformRuntimeMean_lower (by linarith only [hpHalf]) hmid
        (linearFitness w) (allOnes n))
  · let k : ℕ := (n + 1) / 2
    have hk : k ≤ n := by dsimp only [k]; omega
    have hkn : k + 1 ≤ n := by dsimp only [k]; omega
    have hn2 : n ≤ 2 * k := by dsimp only [k]; omega
    have hpow : (2 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := by
      have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
      simpa only [pow_succ, mul_comm] using hh
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / (2 * (2 : ℝ) ^ k) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hnum : 1 / (2 * (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n := by
      have he : 1 / (2 : ℝ) ^ k - 1 / (2 * (2 : ℝ) ^ k) = 1 / (2 * (2 : ℝ) ^ k) := by ring
      linarith only [hinv, he]
    have hnum0 : 0 ≤ 1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n := (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ k)).trans hnum
    have hq0 : 0 < 1 - p := sub_pos.mpr hp1
    have hq : (1 - p) ^ k ≤ (1 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ hq0.le (by linarith only [hmid]) k
    have hratio : (2 : ℝ) ^ k / 2 ≤
        (1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n) / (1 - p) ^ k := by
      calc
        _ = (1 / (2 * (2 : ℝ) ^ k)) / (1 / 4 : ℝ) ^ k := by
          rw [div_pow, one_pow]
          have he : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          rw [he]
          field_simp
        _ ≤ (1 / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ n) / (1 / 4 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hnum0 (pow_pos hq0 k) hq
    have hexp : (4 / 3 : ℝ) ^ n ≤ (2 : ℝ) ^ k := by
      calc
        _ ≤ (4 / 3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) hn2
        _ = ((4 / 3 : ℝ) ^ 2) ^ k := by rw [pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2) k
    exact (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hexp (by norm_num : (0 : ℝ) ≤ 2)).trans hratio)).trans
      (onePlusOne_uniformPrefix_runtimeMean_lower hp0 hp1 w hw hmono k hk)


private theorem signedAffine_globalMaximizers {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (b : ℝ) :
    finiteGlobalMaximizers (fun y => linearFitness w y + b) =
      ({bitStringXor (fun i => decide (w i < 0)) (allOnes n)} : Set (BitString n)) := by
  classical
  let s : BitString n := fun i => decide (w i < 0)
  let t : BitString n := bitStringXor s (allOnes n)
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    funext i
    have hl := hx (mutateWithMask x {i})
    have hd := linearFitness_mutation_delta w x ({i} : MutationMask n)
    have hd' : linearFitness w (mutateWithMask x {i}) - linearFitness w x =
        if x i = false then w i else -w i := by simpa [flipContribution] using hd
    by_cases hneg : w i < 0
    · cases hxi : x i
      · simp [bitStringXor, allOnes, hneg]
      · simp [hxi] at hd'
        change linearFitness w (mutateWithMask x {i}) + b ≤ linearFitness w x + b at hl
        exfalso
        linarith only [hl, hd', hneg]
    · have hpos : 0 < w i := by
        have hnonneg : 0 ≤ w i := le_of_not_gt hneg
        rcases lt_or_eq_of_le hnonneg with hp | he
        · exact hp
        · exact (hw i he.symm).elim
      cases hxi : x i
      · simp [hxi] at hd'
        change linearFitness w (mutateWithMask x {i}) + b ≤ linearFitness w x + b at hl
        exfalso
        linarith only [hl, hd', hpos]
      · simp [bitStringXor, allOnes, hneg]
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change ∀ y, linearFitness w y + b ≤ linearFitness w t + b
    intro y
    refine add_le_add ?_ le_rfl
    unfold linearFitness
    apply Finset.sum_le_sum
    intro i _
    by_cases hneg : w i < 0
    · cases y i <;> simp [t, s, bitStringXor, allOnes, bitValueReal, hneg]
      exact hneg.le
    · have hnonneg : 0 ≤ w i := le_of_not_gt hneg
      cases y i <;> simp [t, s, bitStringXor, allOnes, bitValueReal, hneg]
      exact hnonneg

open scoped Classical

/-- Full high-rate optimization mean lower bound for arbitrary signed,
unsorted, individually nonzero affine coefficients and the actual optimizer set. -/
theorem onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hpHalf : 1 / 2 < p) (hp1 : p < 1)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (b : ℝ) :
    ENNReal.ofReal ((4 / 3 : ℝ) ^ n / 2) ≤
      ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (fun y => linearFitness w y + b))
          (finiteGlobalMaximizers (fun y => linearFitness w y + b)) x := by
  let s : BitString n := fun i => decide (w i < 0)
  let t : BitString n := bitStringXor s (allOnes n)
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -|w i|)
  let g : Fin n → ℝ := fun i => |w (σ i)|
  have hg : PositiveLinearWeights g := fun i => abs_pos.mpr (hw (σ i))
  have hm : NonincreasingLinearWeights g := by
    intro i j hij
    have hh := Tuple.monotone_sort (fun i : Fin n => -|w i|) (show i ≤ j from hij)
    change -|w (σ i)| ≤ -|w (σ j)| at hh
    exact neg_le_neg_iff.mp hh
  have hb := onePlusOne_highRate_uniformRuntimeMean_lower hn hpHalf hp1 g hg hm
  have hsign := onePlusOne_uniformLinearRuntimeMean_abs w p
  dsimp only at hsign
  have hperm := onePlusOne_uniformLinearRuntimeMean_permute (fun i => |w i|) σ p
  have hlinear : ENNReal.ofReal ((4 / 3 : ℝ) ^ n / 2) ≤
      ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (linearFitness w)) ({t} : Set (BitString n)) x := by
    rw [hsign, ← hperm]
    exact hb
  have htarget : finiteGlobalMaximizers (fun y => linearFitness w y + b) = ({t} : Set (BitString n)) :=
    signedAffine_globalMaximizers w hw b
  calc
    _ ≤ ((2 : ENNReal) ^ n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (linearFitness w)) ({t} : Set (BitString n)) x := hlinear
    _ = _ := by
      rw [onePlusOneTransition_add_const]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact (runtimeSup_congr_target (onePlusOneTransition p (linearFitness w))
        (finiteGlobalMaximizers (fun y => linearFitness w y + b)) ({t} : Set (BitString n)) htarget x).symm

private theorem uniformRuntimeMean_ge_reciprocal_targetMass {n : ℕ}
    (P : TransitionMatrix (BitString n)) (hP : IsStochastic P) (z : BitString n)
    (d : ℝ) (hd : 0 < d) (hcap : ∀ x, x ≠ z → P x z ≤ d) :
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^n) / d) ≤
      ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n, runtimeSup P ({z} : Set (BitString n)) x := by
  classical
  let V : BitString n → ℝ := fun y => if y = z then 0 else 1
  have hV : ∀ y, 0 ≤ V y := by intro y; dsimp only [V]; split <;> norm_num
  have hzero : ∀ y ∈ ({z} : Set (BitString n)), V y = 0 := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp [V]
  have hstep : ∀ y ∉ ({z} : Set (BitString n)),
      (∑ u, P y u * (V y - V u)) ≤ d := by
    intro y hy
    have hy' : y ≠ z := by simpa using hy
    have hdrop (u : BitString n) : V y - V u = if u = z then (1 : ℝ) else 0 := by
      by_cases hu : u = z <;> simp [V, hy', hu]
    simp_rw [hdrop, mul_ite, mul_one, mul_zero]
    simpa using hcap y hy'
  have hpoint (x : BitString n) : ENNReal.ofReal (V x / d) ≤
      runtimeSup (P) ({z} : Set (BitString n)) x := by
    by_cases hx : x = z
    · subst x; simp [V]
    · convert (proposed_genericFixedTarget_additiveDrift_runtimeLower _
        hP {z} V hV hzero d hd
        hstep x (by simpa using hx)) using 1
      exact @runtimeSup_congr_target (BitString n) inferInstance
        (P) ({z} : Set (BitString n)) ({z} : Set (BitString n))
        (fun y => Set.decidableSingleton y z)
        (fun y => Classical.propDecidable (y ∈ ({z} : Set (BitString n)))) rfl x
  let K : ℝ := (2 : ℝ) ^ n
  have hK : 0 < K := by dsimp only [K]; positivity
  have hsumV : ∑ x : BitString n, V x = K - 1 := by
    have he (x : BitString n) : V x = 1 - (if x = z then (1 : ℝ) else 0) := by
      by_cases hx : x = z <;> simp [V, hx]
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    simp [K, BitString, Fintype.card_bool, Fintype.card_fin]
  have hsum : ENNReal.ofReal ((K - 1) / d) ≤
      ∑ x : BitString n, runtimeSup (P) ({z} : Set (BitString n)) x := by
    calc
      _ = ENNReal.ofReal (∑ x : BitString n, V x / d) := by rw [← Finset.sum_div, hsumV]
      _ = ∑ x : BitString n, ENNReal.ofReal (V x / d) :=
        ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hV x) hd.le)
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hpoint x)
  have heq : ENNReal.ofReal ((1 - 1 / K) / d) =
      ((2 : ENNReal) ^ n)⁻¹ * ENNReal.ofReal ((K - 1) / d) := by
    have he : (1 - 1 / K) / d = ((K - 1) / d) / K := by field_simp
    rw [he, ENNReal.ofReal_div_of_pos hK]
    have hcast : ENNReal.ofReal K = (2 : ENNReal) ^ n := by simp [K]
    rw [hcast, div_eq_mul_inv, mul_comm]
  change ENNReal.ofReal ((1 - 1 / K) / d) ≤ _
  rw [heq]
  exact mul_le_mul_right hsum (((2 : ENNReal) ^ n)⁻¹)

private theorem rawMutation_targetWeight_le_flipRate {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x z : BitString n) (hx : x ≠ z) :
    pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) z ≤ p := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have himp (M : MutationMask n) (h : mutateWithMask x M = z) : i ∈ M := by
    by_contra hn
    have hh := congrFun h i
    have he : x i = z i := by simpa [mutateWithMask, hn] using hh
    exact hi he
  unfold pushforwardWeight
  calc
    _ ≤ ∑ M : MutationMask n, if i ∈ M then mutationMaskWeight p M else 0 := by
      apply Finset.sum_le_sum
      intro M _
      by_cases hm : mutateWithMask x M = z
      · simp only [if_pos hm, if_pos (himp M hm), le_refl]
      · rw [if_neg hm]
        by_cases hiM : i ∈ M
        · simpa only [if_pos hiM] using mutationMaskWeight_nonneg hp0 hp1 M
        · simp [hiM]
    _ = p := by
      simpa only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] using
        independentBitMask_forcedFlipMass p ({i} : MutationMask n)

/-- Actual nonzero-affine uniform mean lower bound from a mandatory differing-bit flip. -/
theorem onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (b : ℝ) :
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^n) / p) ≤
      ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (fun y => linearFitness w y + b))
          (finiteGlobalMaximizers (fun y => linearFitness w y + b)) x := by
  classical
  let F := fun y : BitString n => linearFitness w y + b
  let P := onePlusOneTransition p F
  let z : BitString n := bitStringXor (fun i => decide (w i < 0)) (allOnes n)
  have ht : finiteGlobalMaximizers F = ({z} : Set (BitString n)) := signedAffine_globalMaximizers w hw b
  have hcap (x : BitString n) (hx : x ≠ z) : P x z ≤ p :=
    (selected_targetWeight_le_raw hp0.le hp1.le F x z hx).trans
      (rawMutation_targetWeight_le_flipRate hp0.le hp1.le x z hx)
  have hb := uniformRuntimeMean_ge_reciprocal_targetMass P
    (onePlusOneTransition_stochastic hp0.le hp1.le F) z p hp0 hcap
  calc
    _ ≤ ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n, runtimeSup P ({z} : Set (BitString n)) x := hb
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact (runtimeSup_congr_target P (finiteGlobalMaximizers F) ({z} : Set (BitString n)) ht x).symm

/-- Actual nonzero-affine uniform mean lower bound from low-rate target proposal mass. -/
theorem onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (b : ℝ) :
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^n) / (1-p)^n) ≤
      ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
        runtimeSup (onePlusOneTransition p (fun y => linearFitness w y + b))
          (finiteGlobalMaximizers (fun y => linearFitness w y + b)) x := by
  classical
  have hp1 : p < 1 := by linarith only [hpHalf]
  let F := fun y : BitString n => linearFitness w y + b
  let P := onePlusOneTransition p F
  let z : BitString n := bitStringXor (fun i => decide (w i < 0)) (allOnes n)
  have ht : finiteGlobalMaximizers F = ({z} : Set (BitString n)) := signedAffine_globalMaximizers w hw b
  have hmax : max p (1-p) = 1-p := max_eq_right (by linarith only [hpHalf])
  have hcap (x : BitString n) (hx : x ≠ z) : P x z ≤ (1-p)^n := by
    apply (selected_targetWeight_le_raw hp0.le hp1.le F x z hx).trans
    simpa only [hmax] using rawMutation_targetWeight_le_max hp0.le hp1.le x z
  have hd : 0 < (1-p)^n := pow_pos (sub_pos.mpr hp1) n
  have hb := uniformRuntimeMean_ge_reciprocal_targetMass P
    (onePlusOneTransition_stochastic hp0.le hp1.le F) z ((1-p)^n) hd hcap
  calc
    _ ≤ ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n, runtimeSup P ({z} : Set (BitString n)) x := hb
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact (runtimeSup_congr_target P (finiteGlobalMaximizers F) ({z} : Set (BitString n)) ht x).symm

private theorem natOrTop_tailCount_eq (u : ENNReal)
    (hu : u = ⊤ ∨ ∃ k : ℕ, u = (k : ENNReal)) :
    (∑' t : ℕ, if (t : ENNReal) < u then (1 : ENNReal) else 0) = u := by
  classical
  rcases hu with rfl | ⟨k, rfl⟩
  · simp
  · have he (t : ℕ) : ((t : ENNReal) < (k : ENNReal)) ↔ t < k := by norm_cast
    simp_rw [he]
    rw [tsum_eq_sum (s := Finset.range k) (by
      intro t ht
      have hn : ¬ t < k := fun h => ht (Finset.mem_range.mpr h)
      simp [hn])]
    have hf : (Finset.range k).filter (fun t => t < k) = Finset.range k := by ext t; simp
    simp [hf]

private theorem lintegral_eq_natTailMassSum {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → ENNReal) (hT : Measurable T) (hNat : IsNatOrTopValued T) (μ : Measure Ω) :
    (∫⁻ ω, T ω ∂μ) = ∑' t : ℕ, μ {ω | (t : ENNReal) < T ω} := by
  classical
  let f : ℕ → Ω → ENNReal := fun t ω => if (t : ENNReal) < T ω then 1 else 0
  have hs (t : ℕ) : MeasurableSet {ω | (t : ENNReal) < T ω} := measurableSet_lt measurable_const hT
  have hf (t : ℕ) : Measurable (f t) := Measurable.ite (hs t) measurable_const measurable_const
  have hi (t : ℕ) : (∫⁻ ω, f t ω ∂μ) = μ {ω | (t : ENNReal) < T ω} := by
    have he : f t = ({ω | (t : ENNReal) < T ω} : Set Ω).indicator (fun _ => (1 : ENNReal)) := by
      funext ω
      simp only [f, Set.indicator_apply, Set.mem_setOf_eq]
    rw [he]
    exact lintegral_indicator_fun_one (hs t)
  calc
    _ = ∫⁻ ω, ∑' t : ℕ, f t ω ∂μ := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => (natOrTop_tailCount_eq (T ω) (hNat ω)).symm)
    _ = ∑' t : ℕ, ∫⁻ ω, f t ω ∂μ := lintegral_tsum (fun t => (hf t).aemeasurable)
    _ = _ := tsum_congr hi

/-- Exactly one uniform initial query makes the actual minimum-count history
policy mean equal the uniform MIN-OneMax mean, retaining index zero and infinity. -/
theorem minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    (∫⁻ path : ℕ → BitString n,
      transitionTrajectoryFirstHittingTime ({allZeros n} : Set (BitString n)) (path 0) path
      ∂uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 (by linarith : p ≤ 1) 0) =
    ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ)))
        ({allZeros n} : Set (BitString n)) x := by
  classical
  have hp1 : p ≤ 1 := by linarith
  let P := onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ))
  let T : (ℕ → BitString n) → ENNReal := fun path =>
    transitionTrajectoryFirstHittingTime ({allZeros n} : Set (BitString n)) (path 0) path
  let μ := uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 0
  let c : ENNReal := ((2 : ENNReal)^n)⁻¹
  let H := Fin 1 → BitString n
  let e : H ≃ BitString n := Equiv.funUnique (Fin 1) (BitString n)
  let f : BitString n → ℕ → ENNReal := fun x t => ENNReal.ofReal (minOneMaxSurvival p t x)
  have hcardH : Fintype.card H = Fintype.card (BitString n) := Fintype.card_congr e
  have hcardBit : (Fintype.card (BitString n) : ENNReal) = (2 : ENNReal)^n := by simp [BitString]
  have htuple (t : ℕ) : (∑ h : H, ENNReal.ofReal (minOneMaxSurvival p t
      (h (historyMinimumCountIndex h)))) = ∑ x : BitString n, f x t := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    exact congrArg (fun x => ENNReal.ofReal (minOneMaxSurvival p t x))
      (congrArg h (Subsingleton.elim _ _))
  have hzeroEvent (t : ℕ) : historyMutationTargetAvoidanceEvent (allZeros n) t =
      historyMutationAvoidanceEvent n t := by
    ext path
    change (∀ j : Finset.Iic t, path j.val ≠ allZeros n) ↔ ∀ j : Finset.Iic t, 0 < oneCount (path j.val)
    apply forall_congr'
    intro j
    exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point (path j.val)))).symm
  have htail (t : ℕ) : μ {path | (t : ENNReal) < T path} = c * ∑ x : BitString n, f x t := by
    change uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 0
      {path | (t : ENNReal) < transitionTrajectoryFirstHittingTime
        ({allZeros n} : Set (BitString n)) (path 0) path} = _
    rw [historyQueryIndex_tail, hzeroEvent]
    have hh := minimumPolicy_uniform_shiftedAvoidance (n := n) hp0 hpHalf hp1 0 t
    change _ = (Fintype.card H : ENNReal)⁻¹ *
      (∑ h : H, ENNReal.ofReal (minOneMaxSurvival p t (h (historyMinimumCountIndex h)))) at hh
    rw [hcardH, hcardBit, htuple] at hh
    simpa only [Nat.zero_add, c] using hh
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp0 hp1 _
  have hlevel : ({allZeros n} : Set (BitString n))ᶜ = {y | 0 < oneCount y} := by
    ext y
    change y ≠ allZeros n ↔ 0 < oneCount y
    exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point y))).symm
  have hruntime (x : BitString n) : runtimeSup P ({allZeros n} : Set (BitString n)) x = ∑' t : ℕ, f x t := by
    rw [candidate_runtimeSup_eq_survival_tsum P {allZeros n} hP]
    apply tsum_congr
    intro t
    have hs : finiteLevelSurvival P ({allZeros n} : Set (BitString n))ᶜ t x =
        minOneMaxSurvival p t x := finiteLevelSurvival_level_congr P _ _ hlevel t x
    exact congrArg ENNReal.ofReal hs
  have hswap : (∑ x : BitString n, ∑' t : ℕ, f x t) = ∑' t : ℕ, ∑ x : BitString n, f x t := by
    calc
      _ = ∑' x : BitString n, ∑' t : ℕ, f x t := by rw [tsum_fintype]
      _ = ∑' t : ℕ, ∑' x : BitString n, f x t := ENNReal.tsum_comm
      _ = _ := by apply tsum_congr; intro t; rw [tsum_fintype]
  have hNat : IsNatOrTopValued T := by
    intro path
    exact isNatOrTopValued_transitionTrajectoryFirstHittingTime ({allZeros n} : Set (BitString n)) (path 0) path
  change (∫⁻ path, T path ∂μ) = c * ∑ x : BitString n, runtimeSup P {allZeros n} x
  calc
    _ = ∑' t : ℕ, μ {path | (t : ENNReal) < T path} :=
      lintegral_eq_natTailMassSum T (measurable_historyMutationTargetQueryIndex (allZeros n)) hNat μ
    _ = ∑' t : ℕ, c * ∑ x : BitString n, f x t := tsum_congr htail
    _ = c * (∑' t : ℕ, ∑ x : BitString n, f x t) := ENNReal.tsum_mul_left
    _ = c * (∑ x : BitString n, ∑' t : ℕ, f x t) := by rw [← hswap]
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun x _ => (hruntime x).symm)

end ECRuntime
