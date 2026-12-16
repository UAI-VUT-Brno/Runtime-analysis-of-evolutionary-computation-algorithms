import ECRuntimeTest.P10AxiomAudit
import ECRuntime.WittMutationRuntimeTail
import ECRuntime.WittMutationDrift
import ECRuntime.WittMutationPotential
import ECRuntime.HistoryMutationFixedScaleLower
import ECRuntime.HistoryMutationSourceAsymptotics
import ECRuntime.HistoryMutationQueryMeanLower
import ECRuntime.OneMaxInitializedRuntimeLower
import ECRuntime.OneMaxUniformInitializationConcentration
import ECRuntime.OneMaxSourceHighStart
import ECRuntime.OneMaxSourceInterval
import ECRuntime.OneMaxIndependentBitLogDrift
import ECRuntime.OneMaxIndependentBitIntervalDrift
import ECRuntime.OneMaxIndependentBitRareCalibration
import ECRuntime.OneMaxIndependentBitRareJump
import ECRuntime.OneMaxIndependentBitSharpDrift
import ECRuntime.HistoryMutationOptimumTransport
import ECRuntime.HistoryMutationUniformInitialization
import ECRuntime.HistoryMutationTrajectory
import ECRuntime.WittAllFixedScaleUpper
import ECRuntime.IndependentBitCountStochasticOrder
import ECRuntime.HistorySelectedMutationCDF
import ECRuntime.HistoryMutationSurvivalComparison
import ECRuntime.IndependentBitFactorialMoment

/-! Compiler-generated P10 statement/axiom pins. Concrete Bernoulli-law
witnesses cover distinct pairs and dimensions zero, one and two. -/

/-- info: @ECRuntime.independentBitMask_forcedFlipMass : ∀ {n : ℕ} (p : ℝ) (forced : ECRuntime.MutationMask n),
  (∑ mask, if forced ⊆ mask then ECRuntime.mutationMaskWeight p mask else 0) = p ^ Finset.card forced
-/
#guard_msgs in
#check @ECRuntime.independentBitMask_forcedFlipMass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_pairFlipMass : ∀ {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (i j : Fin n), i ≠ j → (ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).pairFlipMass i j = p ^ 2
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_pairFlipMass


/-- info: ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_secondFactorialRadiusMoment : ∀ (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1),
  (ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).secondFactorialRadiusMoment =
    ↑n * ↑(n - 1) * p ^ 2
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_secondFactorialRadiusMoment


/-- info: @ECRuntime.wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales : ∀ {c ε : ℝ},
  0 < c →
    0 < ε →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (w : Fin n → ℝ),
          ECRuntime.PositiveLinearWeights w →
            ECRuntime.NonincreasingLinearWeights w →
              ∀ (x : ECRuntime.BitString n),
                ECRuntime.runtimeSup
                    (ECRuntime.onePlusOneTransition (ECRuntime.scaledMutationRate c n) (ECRuntime.linearFitness w))
                    {ECRuntime.allOnes n} x ≤
                  ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * ↑n * Real.log ↑n)
-/
#guard_msgs in
#check @ECRuntime.wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales


/-- info: @ECRuntime.independentBitMutation_oneCount_cdf_antitone : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (a b : ECRuntime.BitString n),
        ECRuntime.oneCount a ≤ ECRuntime.oneCount b →
          ∀ (j : ℕ),
            (ECRuntime.finiteEventMass (ECRuntime.mutationMaskWeight p) fun M =>
                ECRuntime.oneCount (ECRuntime.mutateWithMask b M) ≤ j) ≤
              ECRuntime.finiteEventMass (ECRuntime.mutationMaskWeight p) fun M =>
                ECRuntime.oneCount (ECRuntime.mutateWithMask a M) ≤ j
-/
#guard_msgs in
#check @ECRuntime.independentBitMutation_oneCount_cdf_antitone


/-- info: ECRuntime.MutationHistoryParentPolicy : ℕ → Type
-/
#guard_msgs in
#check @ECRuntime.MutationHistoryParentPolicy


/-- info: @ECRuntime.MutationHistoryParentPolicy.weight : {n : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n → {m : ℕ} → (Fin (m + 1) → ECRuntime.BitString n) → Fin (m + 1) → ℝ
-/
#guard_msgs in
#check @ECRuntime.MutationHistoryParentPolicy.weight


/-- info: @ECRuntime.MutationHistoryParentPolicy.nonneg : ∀ {n : ℕ} (self : ECRuntime.MutationHistoryParentPolicy n) {m : ℕ}
  (h : Fin (m + 1) → ECRuntime.BitString n) (i : Fin (m + 1)), 0 ≤ self.weight h i
-/
#guard_msgs in
#check @ECRuntime.MutationHistoryParentPolicy.nonneg


/-- info: @ECRuntime.MutationHistoryParentPolicy.sum_eq_one : ∀ {n : ℕ} (self : ECRuntime.MutationHistoryParentPolicy n) {m : ℕ}
  (h : Fin (m + 1) → ECRuntime.BitString n), ∑ i, self.weight h i = 1
-/
#guard_msgs in
#check @ECRuntime.MutationHistoryParentPolicy.sum_eq_one


/-- info: @ECRuntime.historyMutationOffspringWeight : {n m : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n → ℝ → (Fin (m + 1) → ECRuntime.BitString n) → ECRuntime.BitString n → ℝ
-/
#guard_msgs in
#check @ECRuntime.historyMutationOffspringWeight


/-- info: @ECRuntime.historyMutationOffspringWeight_isProbabilityRow : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (h : Fin (m + 1) → ECRuntime.BitString n),
        (∀ (y : ECRuntime.BitString n), 0 ≤ ECRuntime.historyMutationOffspringWeight π p h y) ∧
          ∑ y, ECRuntime.historyMutationOffspringWeight π p h y = 1
-/
#guard_msgs in
#check @ECRuntime.historyMutationOffspringWeight_isProbabilityRow


/-- info: @ECRuntime.historyMinimumCountIndex : {n m : ℕ} → (Fin (m + 1) → ECRuntime.BitString n) → Fin (m + 1)
-/
#guard_msgs in
#check @ECRuntime.historyMinimumCountIndex


/-- info: @ECRuntime.historyMinimumCountIndex_minimal : ∀ {n m : ℕ} (h : Fin (m + 1) → ECRuntime.BitString n) (i : Fin (m + 1)),
  ECRuntime.oneCount (h (ECRuntime.historyMinimumCountIndex h)) ≤ ECRuntime.oneCount (h i)
-/
#guard_msgs in
#check @ECRuntime.historyMinimumCountIndex_minimal


/-- info: @ECRuntime.historySelectedMutation_oneCount_cdf_le_minimum : ∀ {n m : ℕ} {p : ℝ}
  (π : ECRuntime.MutationHistoryParentPolicy n),
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (h : Fin (m + 1) → ECRuntime.BitString n) (j : ℕ),
        (ECRuntime.finiteEventMass (ECRuntime.historyMutationOffspringWeight π p h) fun y => ECRuntime.oneCount y ≤ j) ≤
          ECRuntime.finiteEventMass (ECRuntime.mutationMaskWeight p) fun M =>
            ECRuntime.oneCount (ECRuntime.mutateWithMask (h (ECRuntime.historyMinimumCountIndex h)) M) ≤ j
-/
#guard_msgs in
#check @ECRuntime.historySelectedMutation_oneCount_cdf_le_minimum


/-- info: @ECRuntime.minOneMaxSurvival : {n : ℕ} → ℝ → ℕ → ECRuntime.BitString n → ℝ
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival


/-- info: @ECRuntime.historyMutationAvoidance : {n : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n → ℝ → ℕ → {m : ℕ} → (Fin (m + 1) → ECRuntime.BitString n) → ℝ
-/
#guard_msgs in
#check @ECRuntime.historyMutationAvoidance


/-- info: @ECRuntime.minOneMaxSurvival_count_mono : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (t : ℕ) (a b : ECRuntime.BitString n),
        ECRuntime.oneCount a ≤ ECRuntime.oneCount b →
          ECRuntime.minOneMaxSurvival p t a ≤ ECRuntime.minOneMaxSurvival p t b
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival_count_mono


/-- info: @ECRuntime.minOneMaxSurvival_le_historyMutationAvoidance : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (π : ECRuntime.MutationHistoryParentPolicy n) (t : ℕ) {m : ℕ} (h : Fin (m + 1) → ECRuntime.BitString n),
        ECRuntime.minOneMaxSurvival p t (h (ECRuntime.historyMinimumCountIndex h)) ≤
          ECRuntime.historyMutationAvoidance π p t h
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival_le_historyMutationAvoidance


/-- info: @ECRuntime.historyMutationQueryKernel : {n : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n →
    {p : ℝ} →
      0 ≤ p →
        p ≤ 1 → (m : ℕ) → ProbabilityTheory.Kernel (↥(Finset.Iic m) → ECRuntime.BitString n) (ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.historyMutationQueryKernel


/-- info: @ECRuntime.historyMutationQueryKernel_isMarkov : ∀ {n : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n) {p : ℝ}
  (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ),
  ProbabilityTheory.IsMarkovKernel (ECRuntime.historyMutationQueryKernel π hp0 hp1 m)
-/
#guard_msgs in
#check @ECRuntime.historyMutationQueryKernel_isMarkov


/-- info: @ECRuntime.historyMutationTrajectoryMeasure : {n m : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n →
    {p : ℝ} → 0 ≤ p → p ≤ 1 → (Fin (m + 1) → ECRuntime.BitString n) → MeasureTheory.Measure (ℕ → ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectoryMeasure


/-- info: @ECRuntime.historyMutationTrajectoryMeasure_isProbability : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : Fin (m + 1) → ECRuntime.BitString n),
  MeasureTheory.IsProbabilityMeasure (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h)
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectoryMeasure_isProbability


/-- info: ECRuntime.historyMutationAvoidanceEvent : (n : ℕ) → ℕ → Set (ℕ → ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.historyMutationAvoidanceEvent


/-- info: ECRuntime.measurableSet_historyMutationAvoidanceEvent : ∀ (n N : ℕ),
  MeasurableSet (ECRuntime.historyMutationAvoidanceEvent n N)
-/
#guard_msgs in
#check @ECRuntime.measurableSet_historyMutationAvoidanceEvent


/-- info: @ECRuntime.historyMutationTrajectoryMeasure_avoidance : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) (h : Fin (m + 1) → ECRuntime.BitString n),
  (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h) (ECRuntime.historyMutationAvoidanceEvent n (m + t)) =
    ENNReal.ofReal (ECRuntime.historyMutationAvoidance π p t h)
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectoryMeasure_avoidance


/-- info: @ECRuntime.minOneMaxSurvival_le_historyMutationTrajectory_avoidance : ∀ {n m : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (t : ℕ) (h : Fin (m + 1) → ECRuntime.BitString n),
      ENNReal.ofReal (ECRuntime.minOneMaxSurvival p t (h (ECRuntime.historyMinimumCountIndex h))) ≤
        (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h) (ECRuntime.historyMutationAvoidanceEvent n (m + t))
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival_le_historyMutationTrajectory_avoidance


/-- info: ECRuntime.minimumCountHistoryPolicy : (n : ℕ) → ECRuntime.MutationHistoryParentPolicy n
-/
#guard_msgs in
#check @ECRuntime.minimumCountHistoryPolicy


/-- info: @ECRuntime.historyMutationAvoidance_minimumCountPolicy : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (t : ℕ) {m : ℕ} (h : Fin (m + 1) → ECRuntime.BitString n),
        ECRuntime.historyMutationAvoidance (ECRuntime.minimumCountHistoryPolicy n) p t h =
          ECRuntime.minOneMaxSurvival p t (h (ECRuntime.historyMinimumCountIndex h))
-/
#guard_msgs in
#check @ECRuntime.historyMutationAvoidance_minimumCountPolicy


/-- info: @ECRuntime.uniformHistoryMutationTrajectoryMeasure : {n : ℕ} →
  ECRuntime.MutationHistoryParentPolicy n →
    {p : ℝ} → 0 ≤ p → p ≤ 1 → ℕ → MeasureTheory.Measure (ℕ → ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTrajectoryMeasure


/-- info: @ECRuntime.uniformHistoryMutationTrajectoryMeasure_isProbability : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ),
  MeasureTheory.IsProbabilityMeasure (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTrajectoryMeasure_isProbability


/-- info: @ECRuntime.uniformHistoryMutationTrajectory_avoidance_comparison : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (m N : ℕ),
      (ECRuntime.uniformHistoryMutationTrajectoryMeasure (ECRuntime.minimumCountHistoryPolicy n) hp0 hp1 m)
          (ECRuntime.historyMutationAvoidanceEvent n N) ≤
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m) (ECRuntime.historyMutationAvoidanceEvent n N)
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTrajectory_avoidance_comparison


/-- info: @ECRuntime.minOneMax_selected_count : ∀ {n : ℕ} (x : ECRuntime.BitString n) (M : ECRuntime.MutationMask n),
  ECRuntime.oneCount (ECRuntime.selectedAfterMask (fun z => -↑(ECRuntime.oneCount z)) x M) =
    min (ECRuntime.oneCount x) (ECRuntime.oneCount (ECRuntime.mutateWithMask x M))
-/
#guard_msgs in
#check @ECRuntime.minOneMax_selected_count


/-- info: @ECRuntime.minOneMaxSurvival_succ_mask : ∀ {n : ℕ} (p : ℝ) (t : ℕ) (x : ECRuntime.BitString n),
  0 < ECRuntime.oneCount x →
    ECRuntime.minOneMaxSurvival p (t + 1) x =
      ∑ M,
        ECRuntime.mutationMaskWeight p M *
          ECRuntime.minOneMaxSurvival p t (ECRuntime.selectedAfterMask (fun z => -↑(ECRuntime.oneCount z)) x M)
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival_succ_mask


/-- info: @ECRuntime.historyMinimumCount_snoc : ∀ {n m : ℕ} (h : Fin (m + 1) → ECRuntime.BitString n) (y : ECRuntime.BitString n),
  ECRuntime.oneCount (Fin.snoc h y (ECRuntime.historyMinimumCountIndex (Fin.snoc h y))) =
    min (ECRuntime.oneCount (h (ECRuntime.historyMinimumCountIndex h))) (ECRuntime.oneCount y)
-/
#guard_msgs in
#check @ECRuntime.historyMinimumCount_snoc


/-- info: @ECRuntime.bitStringXor : {n : ℕ} → ECRuntime.BitString n → ECRuntime.BitString n → ECRuntime.BitString n
-/
#guard_msgs in
#check @ECRuntime.bitStringXor


/-- info: @ECRuntime.xorHistoryMutationPolicy : {n : ℕ} →
  ECRuntime.BitString n → ECRuntime.MutationHistoryParentPolicy n → ECRuntime.MutationHistoryParentPolicy n
-/
#guard_msgs in
#check @ECRuntime.xorHistoryMutationPolicy


/-- info: @ECRuntime.historyMutationOffspringWeight_xor : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  (z : ECRuntime.BitString n) (p : ℝ) (h : Fin (m + 1) → ECRuntime.BitString n) (y : ECRuntime.BitString n),
  ECRuntime.historyMutationOffspringWeight (ECRuntime.xorHistoryMutationPolicy z π) p
      (fun j => ECRuntime.bitStringXor z (h j)) (ECRuntime.bitStringXor z y) =
    ECRuntime.historyMutationOffspringWeight π p h y
-/
#guard_msgs in
#check @ECRuntime.historyMutationOffspringWeight_xor


/-- info: @ECRuntime.historyMutationTargetAvoidanceEvent : {n : ℕ} → ECRuntime.BitString n → ℕ → Set (ℕ → ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.historyMutationTargetAvoidanceEvent


/-- info: @ECRuntime.historyMutationTrajectory_avoidance_xor : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : Fin (m + 1) → ECRuntime.BitString n) (N : ℕ),
  (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h) (ECRuntime.historyMutationTargetAvoidanceEvent z N) =
    (ECRuntime.historyMutationTrajectoryMeasure (ECRuntime.xorHistoryMutationPolicy z π) hp0 hp1 fun j =>
        ECRuntime.bitStringXor z (h j))
      (ECRuntime.historyMutationAvoidanceEvent n N)
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectory_avoidance_xor


/-- info: @ECRuntime.uniformHistoryMutationTrajectory_arbitraryTarget_comparison : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (m N : ℕ),
      (ECRuntime.uniformHistoryMutationTrajectoryMeasure (ECRuntime.minimumCountHistoryPolicy n) hp0 hp1 m)
          (ECRuntime.historyMutationAvoidanceEvent n N) ≤
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
          (ECRuntime.historyMutationTargetAvoidanceEvent z N)
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTrajectory_arbitraryTarget_comparison


/-- info: @ECRuntime.historyMutationTargetEvaluationCount : {n : ℕ} →
  ECRuntime.BitString n → (ℕ → ECRuntime.BitString n) → ENNReal
-/
#guard_msgs in
#check @ECRuntime.historyMutationTargetEvaluationCount


/-- info: @ECRuntime.historyMutationTargetEvaluationCount_eq_find : ∀ {n : ℕ} (z : ECRuntime.BitString n)
  (path : ℕ → ECRuntime.BitString n),
  ECRuntime.historyMutationTargetEvaluationCount z path = if h : ∃ k, path k = z then ↑(Nat.find h + 1) else ⊤
-/
#guard_msgs in
#check @ECRuntime.historyMutationTargetEvaluationCount_eq_find


/-- info: @ECRuntime.measurable_historyMutationTargetEvaluationCount : ∀ {n : ℕ} (z : ECRuntime.BitString n),
  Measurable (ECRuntime.historyMutationTargetEvaluationCount z)
-/
#guard_msgs in
#check @ECRuntime.measurable_historyMutationTargetEvaluationCount


/-- info: @ECRuntime.isNatOrTopValued_historyMutationTargetEvaluationCount : ∀ {n : ℕ} (z : ECRuntime.BitString n),
  ECRuntime.IsNatOrTopValued (ECRuntime.historyMutationTargetEvaluationCount z)
-/
#guard_msgs in
#check @ECRuntime.isNatOrTopValued_historyMutationTargetEvaluationCount


/-- info: @ECRuntime.runtimeTailEvent_historyMutationTargetEvaluationCount_succ : ∀ {n : ℕ} (z : ECRuntime.BitString n) (N : ℕ),
  ECRuntime.runtimeTailEvent (ECRuntime.historyMutationTargetEvaluationCount z) ↑(N + 1) =
    ECRuntime.historyMutationTargetAvoidanceEvent z N
-/
#guard_msgs in
#check @ECRuntime.runtimeTailEvent_historyMutationTargetEvaluationCount_succ


/-- info: @ECRuntime.uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (m : ℕ),
      ECRuntime.StochasticallyDominated
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure (ECRuntime.minimumCountHistoryPolicy n) hp0 hp1 m)
        (ECRuntime.historyMutationTargetEvaluationCount (ECRuntime.allZeros n))
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
        (ECRuntime.historyMutationTargetEvaluationCount z)
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated


/-- info: @ECRuntime.historyMutationTrajectoryMeasure_map_prefix : ∀ {n m N : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n)
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : Fin (m + 1) → ECRuntime.BitString n) (hN : N ≤ m),
  MeasureTheory.Measure.map (Preorder.frestrictLe N) (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h) =
    MeasureTheory.Measure.dirac fun i => h ⟨↑i, ⋯⟩
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectoryMeasure_map_prefix


/-- info: @ECRuntime.historyMutationTrajectoryMeasure_step : ∀ {n m : ℕ} (π : ECRuntime.MutationHistoryParentPolicy n) {p : ℝ}
  (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : Fin (m + 1) → ECRuntime.BitString n) (s : Set (ℕ → ECRuntime.BitString n)),
  MeasurableSet s →
    (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 h) s =
      ∑ y,
        ENNReal.ofReal (ECRuntime.historyMutationOffspringWeight π p h y) *
          (ECRuntime.historyMutationTrajectoryMeasure π hp0 hp1 (Fin.snoc h y)) s
-/
#guard_msgs in
#check @ECRuntime.historyMutationTrajectoryMeasure_step


/-- info: ECRuntime.mutationPositivePrefix : (n m : ℕ) → Set (↥(Finset.Iic m) → ECRuntime.BitString n)
-/
#guard_msgs in
#check @ECRuntime.mutationPositivePrefix


/-- info: @ECRuntime.measurable_historyMutationTargetQueryIndex : ∀ {n : ℕ} (z : ECRuntime.BitString n),
  Measurable fun path => ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0) path
-/
#guard_msgs in
#check @ECRuntime.measurable_historyMutationTargetQueryIndex


/-- info: @ECRuntime.uniformHistoryMutationTargetQueryIndex_stochasticallyDominated : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (m : ℕ),
      ECRuntime.StochasticallyDominated
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure (ECRuntime.minimumCountHistoryPolicy n) hp0 hp1 m)
        (fun path => ECRuntime.transitionTrajectoryFirstHittingTime {ECRuntime.allZeros n} (path 0) path)
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m) fun path =>
        ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0) path
-/
#guard_msgs in
#check @ECRuntime.uniformHistoryMutationTargetQueryIndex_stochasticallyDominated


/-- info: @ECRuntime.independentBitMask_mixedSubsetMoment : ∀ {n : ℕ} (p : ℝ) (S R T : ECRuntime.MutationMask n),
  Disjoint S R →
    Disjoint S T →
      Disjoint R T →
        ∀ (r : ℕ),
          (∑ M,
              if R ⊆ M ∧ Disjoint T M then ECRuntime.mutationMaskWeight p M * ↑((Finset.card (S ∩ M)).choose r)
              else 0) =
            ↑((Finset.card S).choose r) * p ^ Finset.card R * p ^ r * (1 - p) ^ Finset.card T
-/
#guard_msgs in
#check @ECRuntime.independentBitMask_mixedSubsetMoment


/-- info: @ECRuntime.minOneMax_expectedProgress_le_witt : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p < 1 →
      ∀ (x : ECRuntime.BitString n),
        0 ≤
            ∑ y,
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                (↑(ECRuntime.oneCount x) - ↑(ECRuntime.oneCount y)) ∧
          ∑ y,
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                (↑(ECRuntime.oneCount x) - ↑(ECRuntime.oneCount y)) ≤
            ↑(ECRuntime.oneCount x) * p *
              (1 - p + ↑(ECRuntime.oneCount x) * p ^ 2 / (1 - p)) ^ (n - ECRuntime.oneCount x)
-/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedProgress_le_witt


/-- info: @ECRuntime.independentBitMask_card_tail_le : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (r : ℕ),
        (ECRuntime.finiteEventMass (ECRuntime.mutationMaskWeight p) fun M => r ≤ Finset.card M) ≤ ↑(n.choose r) * p ^ r
-/
#guard_msgs in
#check @ECRuntime.independentBitMask_card_tail_le


/-- info: @ECRuntime.minOneMax_largeDecrease_mass_le : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (x : ECRuntime.BitString n) (r : ℕ),
        0 < r →
          (ECRuntime.finiteEventMass (ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x) fun y =>
              r ≤ ECRuntime.oneCount x - ECRuntime.oneCount y) ≤
            ↑n * p * (↑n * p) ^ (r - 1) / ↑r.factorial
-/
#guard_msgs in
#check @ECRuntime.minOneMax_largeDecrease_mass_le


/-- info: ECRuntime.minOneMax_largeDecrease_eventually_le_rateFailurePower : ∀ᶠ (n : ℕ) in Filter.atTop,
  ∀ (p : ℝ),
    0 < p →
      p ≤ 1 / 2 →
        ∀ (x : ECRuntime.BitString n),
          max (↑n * p) 1 * Real.log ↑n ^ 2 ≤ ↑(ECRuntime.oneCount x) →
            (ECRuntime.finiteEventMass (ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x) fun y =>
                ⌊↑(ECRuntime.oneCount x) / Real.log ↑n⌋₊ + 1 ≤ ECRuntime.oneCount x - ECRuntime.oneCount y) ≤
              p * (1 - p) ^ n / ↑n ^ 3
-/
#guard_msgs in
#check @ECRuntime.minOneMax_largeDecrease_eventually_le_rateFailurePower


/-- info: @ECRuntime.minOneMax_expectedProgress_le_uniformRelative : ∀ {n : ℕ} {p : ℝ},
  0 < n →
    0 < p →
      p ≤ 1 / 2 →
        0 < Real.log ↑n →
          ∀ (x : ECRuntime.BitString n),
            0 < ECRuntime.oneCount x →
              ECRuntime.oneCount x ≤ ⌊↑n / (2 * max (↑n * p) 1 ^ 2 * Real.log ↑n)⌋₊ →
                ∑ y,
                    ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                      (↑(ECRuntime.oneCount x) - ↑(ECRuntime.oneCount y)) ≤
                  ↑(ECRuntime.oneCount x) * p * (1 - p) ^ n * Real.exp (3 / Real.log ↑n)
-/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedProgress_le_uniformRelative


/-- info: @ECRuntime.minOneMaxSourceLogPotential : {n : ℕ} → ℝ → ECRuntime.BitString n → ℝ
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSourceLogPotential


/-- info: ECRuntime.minOneMaxSourceLogPotential_eventual_drift_cap : ∀ᶠ (n : ℕ) in Filter.atTop,
  ∀ (p : ℝ),
    0 < p →
      p ≤ 1 / 2 →
        ∀ (x : ECRuntime.BitString n),
          ∑ y,
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                (ECRuntime.minOneMaxSourceLogPotential p x - ECRuntime.minOneMaxSourceLogPotential p y) ≤
            p * (1 - p) ^ n * (Real.exp (3 / Real.log ↑n) / (1 - 1 / Real.log ↑n) + Real.log ↑n / ↑n ^ 3)
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSourceLogPotential_eventual_drift_cap


/-- info: ECRuntime.minOneMaxSourceLogPotential_eventual_runtimeLower : ∀ᶠ (n : ℕ) in Filter.atTop,
  ∀ (p : ℝ),
    0 < p →
      p ≤ 1 / 2 →
        ∀ (x : ECRuntime.BitString n),
          ENNReal.ofReal
              (ECRuntime.minOneMaxSourceLogPotential p x /
                (p * (1 - p) ^ n * (Real.exp (3 / Real.log ↑n) / (1 - 1 / Real.log ↑n) + Real.log ↑n / ↑n ^ 3))) ≤
            ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun z => -↑(ECRuntime.oneCount z))
              {ECRuntime.allZeros n} x
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSourceLogPotential_eventual_runtimeLower


/-- info: ECRuntime.minOneMaxSourceInterval_eventual : ∀ (C eps : ℝ),
  0 < C →
    0 < eps →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ),
          0 < p →
            p ≤ C * ↑n ^ (-(2 / 3) - eps) →
              have ell := ⌈max (↑n * p) 1 * Real.log ↑n ^ 2⌉₊;
              have U := ⌊↑n / (2 * max (↑n * p) 1 ^ 2 * Real.log ↑n)⌋₊;
              1 ≤ ell ∧
                ell < U ∧
                  U ≤ n ∧
                    min (Real.log ↑n) (Real.log (1 / (p ^ 3 * ↑n ^ 2))) - 3 * Real.log (Real.log ↑n) - Real.log 8 ≤
                      Real.log (↑U / ↑ell)
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSourceInterval_eventual


/-- info: @ECRuntime.oneCount_zero_iff_point : ∀ {n : ℕ} (x : ECRuntime.BitString n),
  ECRuntime.oneCount x = 0 ↔ x = ECRuntime.allZeros n
-/
#guard_msgs in
#check @ECRuntime.oneCount_zero_iff_point


/-- info: ECRuntime.minOneMaxSource_highStart_eventual_runtimeLower : ∀ (C eps : ℝ),
  0 < C →
    0 < eps →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ),
          0 < p →
            p ≤ C * ↑n ^ (-(2 / 3) - eps) →
              have U := ⌊↑n / (2 * max (↑n * p) 1 ^ 2 * Real.log ↑n)⌋₊;
              have M := min (Real.log ↑n) (Real.log (1 / (p ^ 3 * ↑n ^ 2))) - 3 * Real.log (Real.log ↑n) - Real.log 8;
              have delta :=
                p * (1 - p) ^ n * (Real.exp (3 / Real.log ↑n) / (1 - 1 / Real.log ↑n) + Real.log ↑n / ↑n ^ 3);
              ∀ (x : ECRuntime.BitString n),
                U ≤ ECRuntime.oneCount x →
                  ENNReal.ofReal (M / delta) ≤
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun z => -↑(ECRuntime.oneCount z))
                      {ECRuntime.allZeros n} x
-/
#guard_msgs in
#check @ECRuntime.minOneMaxSource_highStart_eventual_runtimeLower


/-- info: ECRuntime.binomial_upperTail_le_gaussian : ∀ (n k : ℕ),
  0 < n → ↑n / 2 ≤ ↑k → (∑ i ∈ Finset.Icc k n, ↑(n.choose i)) / 2 ^ n ≤ Real.exp (-2 * (↑k - ↑n / 2) ^ 2 / ↑n) -/
#guard_msgs in
#check @ECRuntime.binomial_upperTail_le_gaussian


/-- info: @ECRuntime.uniformHistoryMinimumCount_lowerTail_le : ∀ {n m U : ℕ},
  0 < n →
    ↑U ≤ ↑n / 4 →
      (∑ h, if ECRuntime.oneCount (h (ECRuntime.historyMinimumCountIndex h)) < U then 1 else 0) /
          ↑(Fintype.card (Fin (m + 1) → ECRuntime.BitString n)) ≤
        ↑(m + 1) * Real.exp (-↑n / 8) -/
#guard_msgs in
#check @ECRuntime.uniformHistoryMinimumCount_lowerTail_le


/-- info: ECRuntime.uniformHistoryMinimumCount_source_lowerTail_tendsto : ∀ (m : ℕ → ℕ) (p : ℕ → ℝ) (C : ℝ) (k : ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, ↑(m n + 1) ≤ C * ↑n ^ k) →
    Filter.Tendsto
      (fun n =>
        have U := ⌊↑n / (2 * max (↑n * p n) 1 ^ 2 * Real.log ↑n)⌋₊;
        (∑ h, if ECRuntime.oneCount (h (ECRuntime.historyMinimumCountIndex h)) < U then 1 else 0) /
          ↑(Fintype.card (Fin (m n + 1) → ECRuntime.BitString n)))
      Filter.atTop (nhds 0) -/
#guard_msgs in
#check @ECRuntime.uniformHistoryMinimumCount_source_lowerTail_tendsto


/-- info: ECRuntime.minOneMaxSource_uniformInitialization_eventual_runtimeLower : ∀ (C eps : ℝ),
  0 < C →
    0 < eps →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ),
          0 < p →
            p ≤ C * ↑n ^ (-(2 / 3) - eps) →
              have M := min (Real.log ↑n) (Real.log (1 / (p ^ 3 * ↑n ^ 2))) - 3 * Real.log (Real.log ↑n) - Real.log 8;
              have delta :=
                p * (1 - p) ^ n * (Real.exp (3 / Real.log ↑n) / (1 - 1 / Real.log ↑n) + Real.log ↑n / ↑n ^ 3);
              ∀ (m : ℕ),
                ENNReal.ofReal (1 - ↑(m + 1) * Real.exp (-↑n / 8)) * ENNReal.ofReal (M / delta) ≤
                  (↑(Fintype.card (Fin (m + 1) → ECRuntime.BitString n)))⁻¹ *
                    ∑ h,
                      ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun z => -↑(ECRuntime.oneCount z))
                        {ECRuntime.allZeros n} (h (ECRuntime.historyMinimumCountIndex h)) -/
#guard_msgs in
#check @ECRuntime.minOneMaxSource_uniformInitialization_eventual_runtimeLower


/-- info: @ECRuntime.finiteLevelSurvival_level_congr : ∀ {α : Type u_1} [inst : Fintype α] (P : ECRuntime.TransitionMatrix α)
  (A B : Set α) [dA : DecidablePred fun x => x ∈ A] [dB : DecidablePred fun x => x ∈ B],
  A = B → ∀ (t : ℕ) (x : α), ECRuntime.finiteLevelSurvival P A t x = ECRuntime.finiteLevelSurvival P B t x -/
#guard_msgs in
#check @ECRuntime.finiteLevelSurvival_level_congr


/-- info: ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_meanLower : ∀ (C eps : ℝ),
  0 < C →
    0 < eps →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ) (hp0 : 0 < p),
          p ≤ C * ↑n ^ (-(2 / 3) - eps) →
            ∀ (hp1 : p ≤ 1),
              have M := min (Real.log ↑n) (Real.log (1 / (p ^ 3 * ↑n ^ 2))) - 3 * Real.log (Real.log ↑n) - Real.log 8;
              have delta :=
                p * (1 - p) ^ n * (Real.exp (3 / Real.log ↑n) / (1 - 1 / Real.log ↑n) + Real.log ↑n / ↑n ^ 3);
              ∀ (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
                ENNReal.ofReal (1 - ↑(m + 1) * Real.exp (-↑n / 8)) * ENNReal.ofReal (M / delta) ≤
                  ∫⁻ (path : ℕ → ECRuntime.BitString n),
                    ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                      path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π ⋯ hp1 m -/
#guard_msgs in
#check @ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_meanLower



/-- info: ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_normalizedLower : ∀ (C eps B theta : ℝ) (k : ℕ),
  0 < C →
    0 < eps →
      0 < B →
        0 < theta →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (p : ℝ) (hp0 : 0 < p),
              p ≤ C * ↑n ^ (-(2 / 3) - eps) →
                ∀ (hp1 : p ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
                  ↑(m + 1) ≤ B * ↑n ^ k →
                    ENNReal.ofReal
                        ((1 - theta) * min (Real.log ↑n) (Real.log (1 / (p ^ 3 * ↑n ^ 2))) / (p * (1 - p) ^ n)) ≤
                      ∫⁻ (path : ℕ → ECRuntime.BitString n),
                        ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                          path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π ⋯ hp1 m -/
#guard_msgs in
#check @ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_normalizedLower



/-- info: ECRuntime.mutationBased_fixedScale_eventual_queryMeanLower : ∀ (c B theta : ℝ) (k : ℕ) (hc : 0 < c),
  0 < B →
    0 < theta →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (hp1 : c / ↑n ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
          ↑(m + 1) ≤ B * ↑n ^ k →
            ENNReal.ofReal ((1 - theta) * (Real.exp c / c) * ↑n * Real.log ↑n) ≤
              ∫⁻ (path : ℕ → ECRuntime.BitString n),
                ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                  path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π ⋯ hp1 m -/
#guard_msgs in
#check @ECRuntime.mutationBased_fixedScale_eventual_queryMeanLower


/-- info: ECRuntime.mutationBased_substandard_eventual_queryMeanLower : ∀ (p : ℕ → ℝ),
  (∀ᶠ (n : ℕ) in Filter.atTop, 0 < p n) →
    Filter.Tendsto (fun n => ↑n * p n) Filter.atTop (nhds 0) →
      ∀ (A B : ℝ) (k : ℕ),
        0 < A →
          0 < B →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (hp0 : 0 ≤ p n) (hp1 : p n ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n)
                (z : ECRuntime.BitString n) (m : ℕ),
                ↑(m + 1) ≤ B * ↑n ^ k →
                  ENNReal.ofReal (A * ↑n * Real.log ↑n) ≤
                    ∫⁻ (path : ℕ → ECRuntime.BitString n),
                      ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                        path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
-/
#guard_msgs in
#check @ECRuntime.mutationBased_substandard_eventual_queryMeanLower


/-- info: ECRuntime.mutationBased_superstandard_smallRate_eventual_queryMeanLower : ∀ (p : ℕ → ℝ) (C eps : ℝ),
  0 < C →
    0 < eps →
      Filter.Tendsto (fun n => ↑n * p n) Filter.atTop Filter.atTop →
        (∀ᶠ (n : ℕ) in Filter.atTop, p n ≤ C * ↑n ^ (-(2 / 3) - eps)) →
          ∀ (A B : ℝ) (k : ℕ),
            0 < A →
              0 < B →
                ∀ᶠ (n : ℕ) in Filter.atTop,
                  ∀ (hp0 : 0 ≤ p n) (hp1 : p n ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n)
                    (z : ECRuntime.BitString n) (m : ℕ),
                    ↑(m + 1) ≤ B * ↑n ^ k →
                      ENNReal.ofReal (A * ↑n * Real.log ↑n) ≤
                        ∫⁻ (path : ℕ → ECRuntime.BitString n),
                          ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                            path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
-/
#guard_msgs in
#check @ECRuntime.mutationBased_superstandard_smallRate_eventual_queryMeanLower


/-- info: @ECRuntime.historyMutationOffspringWeight_target_le : ∀ {n m : ℕ} {p : ℝ} (π : ECRuntime.MutationHistoryParentPolicy n),
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (h : Fin (m + 1) → ECRuntime.BitString n) (z : ECRuntime.BitString n),
        ECRuntime.historyMutationOffspringWeight π p h z ≤ (1 - p) ^ n
-/
#guard_msgs in
#check @ECRuntime.historyMutationOffspringWeight_target_le


/-- info: @ECRuntime.uniformTuple_coordinate_mean : ∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : Fintype α] [Nonempty α] (i : ι) (f : α → ℝ),
  (∑ h, f (h i)) / ↑(Fintype.card (ι → α)) = (∑ x, f x) / ↑(Fintype.card α)
-/
#guard_msgs in
#check @ECRuntime.uniformTuple_coordinate_mean


/-- info: @ECRuntime.mutationBased_uniformInitialization_finite_avoidance_lower : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p),
  p ≤ 1 / 2 →
    ∀ (hp1 : p ≤ 1) (m t : ℕ),
      ENNReal.ofReal (1 - ↑(m + 1) / 2 ^ n - ↑t * (1 - p) ^ n) ≤
        (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
          (ECRuntime.historyMutationTargetAvoidanceEvent z (m + t))
-/
#guard_msgs in
#check @ECRuntime.mutationBased_uniformInitialization_finite_avoidance_lower


/-- info: ECRuntime.mutationBased_largeRate_eventual_queryMeanLower : ∀ (B : ℝ) (k : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (p : ℝ) (hp0 : 0 ≤ p),
      p ≤ 1 / 2 →
        ∀ (hp1 : p ≤ 1),
          ↑n ^ (-(3 / 4)) ≤ p →
            ∀ (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
              ↑(m + 1) ≤ B * ↑n ^ k →
                ENNReal.ofReal (↑n ^ 3 / 2) ≤
                  ∫⁻ (path : ℕ → ECRuntime.BitString n),
                    ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                      path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
-/
#guard_msgs in
#check @ECRuntime.mutationBased_largeRate_eventual_queryMeanLower


/-- info: ECRuntime.mutationBased_superstandard_eventual_queryMeanLower : ∀ (p : ℕ → ℝ),
  Filter.Tendsto (fun n => ↑n * p n) Filter.atTop Filter.atTop →
    ∀ (A B : ℝ) (k : ℕ),
      0 < A →
        0 < B →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (hp0 : 0 ≤ p n),
              p n ≤ 1 / 2 →
                ∀ (hp1 : p n ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
                  ↑(m + 1) ≤ B * ↑n ^ k →
                    ENNReal.ofReal (A * ↑n * Real.log ↑n) ≤
                      ∫⁻ (path : ℕ → ECRuntime.BitString n),
                        ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                          path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
-/
#guard_msgs in
#check @ECRuntime.mutationBased_superstandard_eventual_queryMeanLower


/-- info: ECRuntime.mutationBased_largeRate_eventual_queryTailLower : ∀ (c eps B : ℝ) (k : ℕ),
  0 < c →
    0 < eps →
      ∃ alpha,
        0 < alpha ∧
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (p : ℝ) (hp0 : 0 ≤ p),
              p ≤ 1 / 2 →
                ∀ (hp1 : p ≤ 1),
                  c * ↑n ^ (eps - 1) ≤ p →
                    ∀ (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
                      ↑(m + 1) ≤ B * ↑n ^ k →
                        ENNReal.ofReal (1 - 2 ^ (-(alpha * ↑n ^ eps))) ≤
                          (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
                            (ECRuntime.runtimeTailEvent
                              (fun path => ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0) path)
                              (ENNReal.ofReal (2 ^ (alpha * ↑n ^ eps))))
-/
#guard_msgs in
#check @ECRuntime.mutationBased_largeRate_eventual_queryTailLower


/-- info: @ECRuntime.historyMutation_uniformInitialization_finite_avoidance_lower : ∀ {n : ℕ}
  (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (m t : ℕ),
  ENNReal.ofReal (1 - ↑(m + 1) / 2 ^ n - ↑t * max p (1 - p) ^ n) ≤
    (ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
      (ECRuntime.historyMutationTargetAvoidanceEvent z (m + t))
-/
#guard_msgs in
#check @ECRuntime.historyMutation_uniformInitialization_finite_avoidance_lower


/-- info: ECRuntime.historyMutation_moderateRate_eventual_queryMeanLower : ∀ (B : ℝ) (k : ℕ),
  ∃ a,
    0 < a ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ) (hp0 : 0 ≤ p),
          1 / 4 ≤ p →
            p ≤ 3 / 4 →
              ∀ (hp1 : p ≤ 1) (π : ECRuntime.MutationHistoryParentPolicy n) (z : ECRuntime.BitString n) (m : ℕ),
                ↑(m + 1) ≤ B * ↑n ^ k →
                  ENNReal.ofReal (Real.exp (a * ↑n) / 2) ≤
                    ∫⁻ (path : ℕ → ECRuntime.BitString n),
                      ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                        path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
-/
#guard_msgs in
#check @ECRuntime.historyMutation_moderateRate_eventual_queryMeanLower


/-- info: @ECRuntime.onePlusOne_moderateRate_uniformRuntimeMean_lower : ∀ {n : ℕ} {p : ℝ},
  1 / 4 ≤ p →
    p ≤ 3 / 4 →
      ∀ (fitness : ECRuntime.BitString n → ℝ) (z : ECRuntime.BitString n),
        ENNReal.ofReal ((1 - 1 / 2 ^ n) / (3 / 4) ^ n) ≤
          (2 ^ n)⁻¹ * ∑ x, ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fitness) {z} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_moderateRate_uniformRuntimeMean_lower


/-- info: @ECRuntime.linearFitness_topPrefix_le_imp_oneCount : ∀ {n : ℕ} (w : Fin n → ℝ),
  ECRuntime.PositiveLinearWeights w →
    ECRuntime.NonincreasingLinearWeights w →
      ∀ k ≤ n,
        ∀ (x : ECRuntime.BitString n),
          (∑ i, if ↑i < k then w i else 0) ≤ ECRuntime.linearFitness w x → k ≤ ECRuntime.oneCount x
-/
#guard_msgs in
#check @ECRuntime.linearFitness_topPrefix_le_imp_oneCount


/-- info: @ECRuntime.onePlusOne_uniformPrefix_runtimeMean_lower : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p < 1 →
      ∀ (w : Fin n → ℝ),
        ECRuntime.PositiveLinearWeights w →
          ECRuntime.NonincreasingLinearWeights w →
            ∀ k ≤ n,
              ENNReal.ofReal ((1 / 2 ^ k - 1 / 2 ^ n) / (1 - p) ^ k) ≤
                (2 ^ n)⁻¹ *
                  ∑ x,
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w))
                      {ECRuntime.allOnes n} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_uniformPrefix_runtimeMean_lower


/-- info: @ECRuntime.onePlusOne_highRate_uniformRuntimeMean_lower : ∀ {n : ℕ} {p : ℝ},
  2 ≤ n →
    1 / 2 < p →
      p < 1 →
        ∀ (w : Fin n → ℝ),
          ECRuntime.PositiveLinearWeights w →
            ECRuntime.NonincreasingLinearWeights w →
              ENNReal.ofReal ((4 / 3) ^ n / 2) ≤
                (2 ^ n)⁻¹ *
                  ∑ x,
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w))
                      {ECRuntime.allOnes n} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_highRate_uniformRuntimeMean_lower


/-- info: @ECRuntime.onePlusOneTransition_xor : ∀ {n : ℕ} (s : ECRuntime.BitString n) (fitness : ECRuntime.BitString n → ℝ)
  (p : ℝ) (x y : ECRuntime.BitString n),
  ECRuntime.onePlusOneTransition p (fun z => fitness (ECRuntime.bitStringXor s z)) (ECRuntime.bitStringXor s x)
      (ECRuntime.bitStringXor s y) =
    ECRuntime.onePlusOneTransition p fitness x y
-/
#guard_msgs in
#check @ECRuntime.onePlusOneTransition_xor


/-- info: @ECRuntime.onePlusOne_runtimeSup_xor : ∀ {n : ℕ} (s : ECRuntime.BitString n) (fitness : ECRuntime.BitString n → ℝ)
  (p : ℝ) (z x : ECRuntime.BitString n),
  ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => fitness (ECRuntime.bitStringXor s y))
      {ECRuntime.bitStringXor s z} (ECRuntime.bitStringXor s x) =
    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fitness) {z} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_runtimeSup_xor


/-- info: @ECRuntime.onePlusOne_uniformRuntimeMean_xor : ∀ {n : ℕ} (s : ECRuntime.BitString n)
  (fitness : ECRuntime.BitString n → ℝ) (p : ℝ) (z : ECRuntime.BitString n),
  (2 ^ n)⁻¹ *
      ∑ y,
        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun x => fitness (ECRuntime.bitStringXor s x))
          {ECRuntime.bitStringXor s z} y =
    (2 ^ n)⁻¹ * ∑ x, ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fitness) {z} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_uniformRuntimeMean_xor


/-- info: @ECRuntime.onePlusOne_uniformLinearRuntimeMean_abs : ∀ {n : ℕ} (w : Fin n → ℝ) (p : ℝ),
  have s := fun i => decide (w i < 0);
  (2 ^ n)⁻¹ *
      ∑ x,
        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w))
          {ECRuntime.bitStringXor s (ECRuntime.allOnes n)} x =
    (2 ^ n)⁻¹ *
      ∑ x,
        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness fun i => |w i|))
          {ECRuntime.allOnes n} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_uniformLinearRuntimeMean_abs


/-- info: @ECRuntime.onePlusOneTransition_add_const : ∀ {n : ℕ} (fitness : ECRuntime.BitString n → ℝ) (c p : ℝ),
  (ECRuntime.onePlusOneTransition p fun x => fitness x + c) = ECRuntime.onePlusOneTransition p fitness
-/
#guard_msgs in
#check @ECRuntime.onePlusOneTransition_add_const


/-- info: @ECRuntime.onePlusOne_uniformLinearRuntimeMean_permute : ∀ {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : ℝ),
  (2 ^ n)⁻¹ *
      ∑ x,
        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness fun i => w (σ i)))
          {ECRuntime.allOnes n} x =
    (2 ^ n)⁻¹ *
      ∑ x, ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w)) {ECRuntime.allOnes n} x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_uniformLinearRuntimeMean_permute


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower : ∀ {n : ℕ} {p : ℝ},
  2 ≤ n →
    1 / 2 < p →
      p < 1 →
        ∀ (w : Fin n → ℝ),
          (∀ (i : Fin n), w i ≠ 0) →
            ∀ (b : ℝ),
              ENNReal.ofReal ((4 / 3) ^ n / 2) ≤
                (2 ^ n)⁻¹ *
                  ∑ x,
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => ECRuntime.linearFitness w y + b)
                      (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x
-/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower



/-- info: @ECRuntime.wittAdaptivePotentialWeight : {n : ℕ} → ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ -/
#guard_msgs in
#check @ECRuntime.wittAdaptivePotentialWeight


/-- info: @ECRuntime.wittAdaptivePotentialWeight_geometry : ∀ {n : ℕ} {p alpha : ℝ},
  0 < p →
    p < 1 →
      1 < alpha →
        ∀ (w : Fin n → ℝ),
          ECRuntime.PositiveLinearWeights w →
            ECRuntime.NonincreasingLinearWeights w →
              have B := 1 + alpha * p / (1 - p) ^ (n - 1);
              have G := fun i => B ^ (n - 1 - ↑i);
              have g := ECRuntime.wittAdaptivePotentialWeight p alpha w;
              (∀ (i : Fin n), 1 ≤ g i ∧ g i ≤ G i) ∧
                (∀ (i j : Fin n), i ≤ j → g i / w i ≤ g j / w j ∧ g j ≤ g i) ∧
                  (∀ (i j : Fin n), ↑j = ↑i + 1 → g i = min (G i) (g j * w i / w j)) ∧
                    ∀ (i : Fin n), ∃ k, i ≤ k ∧ g k = G k ∧ g i / w i = G k / w k ∧ ∀ j ≤ k, g j / w j ≤ g i / w i -/
#guard_msgs in
#check @ECRuntime.wittAdaptivePotentialWeight_geometry


/-- info: @ECRuntime.wittAdaptivePotential_drift_lower : ∀ {n : ℕ},
  2 ≤ n →
    ∀ {p alpha : ℝ},
      0 < p →
        p < 1 →
          1 < alpha →
            ∀ (w : Fin n → ℝ),
              ECRuntime.PositiveLinearWeights w →
                ECRuntime.NonincreasingLinearWeights w →
                  ∀ (x : ECRuntime.BitString n),
                    p * (1 - p) ^ (n - 1) * (1 - 1 / alpha) *
                        ECRuntime.linearErrorPotential (ECRuntime.wittAdaptivePotentialWeight p alpha w) x ≤
                      ECRuntime.driftAt (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w))
                        (ECRuntime.linearErrorPotential (ECRuntime.wittAdaptivePotentialWeight p alpha w)) x -/
#guard_msgs in
#check @ECRuntime.wittAdaptivePotential_drift_lower


/-- info: @ECRuntime.wittAdaptivePotential_initial_bounds : ∀ {n : ℕ},
  0 < n →
    ∀ {p alpha : ℝ},
      0 < p →
        p < 1 →
          1 < alpha →
            ∀ (w : Fin n → ℝ),
              ECRuntime.PositiveLinearWeights w →
                ECRuntime.NonincreasingLinearWeights w →
                  ∀ (x : ECRuntime.BitString n),
                    x ≠ ECRuntime.allOnes n →
                      have V := ECRuntime.linearErrorPotential (ECRuntime.wittAdaptivePotentialWeight p alpha w) x;
                      have s := (1 - p) ^ (n - 1);
                      1 ≤ V ∧ Real.log V ≤ ↑n * alpha * p / s + Real.log (s / p) - Real.log alpha -/
#guard_msgs in
#check @ECRuntime.wittAdaptivePotential_initial_bounds


/-- info: @ECRuntime.wittAdaptive_runtimeSup_le_source_b1 : ∀ {n : ℕ},
  0 < n →
    ∀ {p alpha : ℝ},
      0 < p →
        p < 1 →
          1 < alpha →
            ∀ (w : Fin n → ℝ),
              ECRuntime.PositiveLinearWeights w →
                ECRuntime.NonincreasingLinearWeights w →
                  ∀ (x : ECRuntime.BitString n),
                    have s := (1 - p) ^ (n - 1);
                    have b :=
                      s⁻¹ *
                        (↑n * alpha ^ 2 * s⁻¹ / (alpha - 1) +
                          alpha * (Real.log (1 / p) + ↑(n - 1) * Real.log (1 - p) + 1) / ((alpha - 1) * p));
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w))
                        (ECRuntime.oneMaxTarget n) x ≤
                      ENNReal.ofReal b -/
#guard_msgs in
#check @ECRuntime.wittAdaptive_runtimeSup_le_source_b1


/-- info: @ECRuntime.wittAdaptive_firstHittingTime_tailMass_le_source_br : ∀ {n : ℕ},
  0 < n →
    ∀ {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1),
      1 < alpha →
        ∀ (w : Fin n → ℝ),
          ECRuntime.PositiveLinearWeights w →
            ECRuntime.NonincreasingLinearWeights w →
              ∀ [inst : MeasurableSpace (ECRuntime.BitString n)]
                [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)] (x : ECRuntime.BitString n) (r : ℝ),
                0 < r →
                  have s := (1 - p) ^ (n - 1);
                  have b :=
                    s⁻¹ *
                      (↑n * alpha ^ 2 * s⁻¹ / (alpha - 1) +
                        alpha * (Real.log (1 / p) + ↑(n - 1) * Real.log (1 - p) + r) / ((alpha - 1) * p));
                  ECRuntime.runtimeTailMass
                      (ECRuntime.transitionTrajectoryMeasure
                        (ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness w)) ⋯ x)
                      (ECRuntime.transitionTrajectoryFirstHittingTime (ECRuntime.oneMaxTarget n) x) (ENNReal.ofReal b) ≤
                    ENNReal.ofReal (Real.exp (-r)) -/
#guard_msgs in
#check @ECRuntime.wittAdaptive_firstHittingTime_tailMass_le_source_br


/-- info: @ECRuntime.onePlusOne_affine_normalization : ∀ {n : ℕ} (w : Fin n → ℝ),
  (∀ (i : Fin n), w i ≠ 0) →
    ∀ (c : ℝ),
      ∃ e a,
        ECRuntime.PositiveLinearWeights a ∧
          ECRuntime.NonincreasingLinearWeights a ∧
            (∀ (p : ℝ) (x y : ECRuntime.BitString n),
                ECRuntime.onePlusOneTransition p (ECRuntime.linearFitness a) (e x) (e y) =
                  ECRuntime.onePlusOneTransition p (fun z => ECRuntime.linearFitness w z + c) x y) ∧
              ∀ (x : ECRuntime.BitString n),
                (x ∈ ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + c) ↔
                  e x = ECRuntime.allOnes n -/
#guard_msgs in
#check @ECRuntime.onePlusOne_affine_normalization


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_le_source_b1 : ∀ {n : ℕ},
  0 < n →
    ∀ {p alpha : ℝ},
      0 < p →
        p < 1 →
          1 < alpha →
            ∀ (w : Fin n → ℝ),
              (∀ (i : Fin n), w i ≠ 0) →
                ∀ (c : ℝ) (x : ECRuntime.BitString n),
                  have s := (1 - p) ^ (n - 1);
                  have b :=
                    s⁻¹ *
                      (↑n * alpha ^ 2 * s⁻¹ / (alpha - 1) +
                        alpha * (Real.log (1 / p) + ↑(n - 1) * Real.log (1 - p) + 1) / ((alpha - 1) * p));
                  ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun z => ECRuntime.linearFitness w z + c)
                      (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + c) x ≤
                    ENNReal.ofReal b -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_le_source_b1


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br : ∀ {n : ℕ},
  0 < n →
    ∀ {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1),
      1 < alpha →
        ∀ (w : Fin n → ℝ),
          (∀ (i : Fin n), w i ≠ 0) →
            ∀ (c : ℝ) [inst : MeasurableSpace (ECRuntime.BitString n)]
              [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)] (x : ECRuntime.BitString n) (r : ℝ),
              0 < r →
                have s := (1 - p) ^ (n - 1);
                have b :=
                  s⁻¹ *
                    (↑n * alpha ^ 2 * s⁻¹ / (alpha - 1) +
                      alpha * (Real.log (1 / p) + ↑(n - 1) * Real.log (1 - p) + r) / ((alpha - 1) * p));
                ECRuntime.runtimeTailMass
                    (ECRuntime.transitionTrajectoryMeasure
                      (ECRuntime.onePlusOneTransition p fun z => ECRuntime.linearFitness w z + c) ⋯ x)
                    (ECRuntime.transitionTrajectoryFirstHittingTime
                      (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + c) x)
                    (ENNReal.ofReal b) ≤
                  ENNReal.ofReal (Real.exp (-r)) -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper : ∀ {c ε η : ℝ},
  0 < c →
    0 < ε →
      0 < η →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∃ (hp0 : 0 < ECRuntime.scaledMutationRate c n) (hp1 : ECRuntime.scaledMutationRate c n < 1),
            ∀ (w : Fin n → ℝ),
              (∀ (i : Fin n), w i ≠ 0) →
                ∀ (offset : ℝ) (x : ECRuntime.BitString n),
                  ECRuntime.runtimeTailMass
                      (ECRuntime.transitionTrajectoryMeasure
                        (ECRuntime.onePlusOneTransition (ECRuntime.scaledMutationRate c n) fun z =>
                          ECRuntime.linearFitness w z + offset)
                        ⋯ x)
                      (ECRuntime.transitionTrajectoryFirstHittingTime
                        (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x)
                      (ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * ↑n * Real.log ↑n)) ≤
                    ENNReal.ofReal η -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper : ∀ {c ε : ℝ},
  0 < c →
    0 < ε →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (w : Fin n → ℝ),
          (∀ (i : Fin n), w i ≠ 0) →
            ∀ (offset : ℝ) (x : ECRuntime.BitString n),
              ECRuntime.runtimeSup
                  (ECRuntime.onePlusOneTransition (ECRuntime.scaledMutationRate c n) fun z =>
                    ECRuntime.linearFitness w z + offset)
                  (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x ≤
                ENNReal.ofReal ((1 + ε) * (Real.exp c / c) * ↑n * Real.log ↑n) -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper


/-- info: ECRuntime.onePlusOne_nonzeroAffine_polynomial_runtime_and_tail : ∀ (p : ℕ → ℝ) (C K : ℝ),
  0 < K →
    (p =O[Filter.atTop] fun n => Real.log ↑n / ↑n) →
      (∀ᶠ (n : ℕ) in Filter.atTop, K * ↑n ^ (-C) ≤ p n) →
        ∃ e,
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∃ (hp0 : 0 < p n) (hp1 : p n < 1),
              ∀ (w : Fin n → ℝ),
                (∀ (i : Fin n), w i ≠ 0) →
                  ∀ (offset : ℝ) (x : ECRuntime.BitString n),
                    ECRuntime.runtimeSup
                          (ECRuntime.onePlusOneTransition (p n) fun z => ECRuntime.linearFitness w z + offset)
                          (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x ≤
                        ENNReal.ofReal (↑n ^ e) ∧
                      ECRuntime.runtimeTailMass
                          (ECRuntime.transitionTrajectoryMeasure
                            (ECRuntime.onePlusOneTransition (p n) fun z => ECRuntime.linearFitness w z + offset) ⋯ x)
                          (ECRuntime.transitionTrajectoryFirstHittingTime
                            (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x)
                          (ENNReal.ofReal (↑n ^ e)) ≤
                        ENNReal.ofReal (↑n)⁻¹ -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_polynomial_runtime_and_tail


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1 : ∀ {n : ℕ},
  4 ≤ n →
    ∀ (w : Fin n → ℝ),
      (∀ (i : Fin n), w i ≠ 0) →
        ∀ (offset : ℝ) (x : ECRuntime.BitString n),
          ECRuntime.runtimeSup
              (ECRuntime.onePlusOneTransition (ECRuntime.standardMutationRate n) fun z =>
                ECRuntime.linearFitness w z + offset)
              (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x ≤
            ENNReal.ofReal (Real.exp 1 * ↑n * (Real.log ↑n + 2)) -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1 : ∀ {n : ℕ} (hn : 4 ≤ n)
  (w : Fin n → ℝ),
  (∀ (i : Fin n), w i ≠ 0) →
    ∀ (offset : ℝ) [inst : MeasurableSpace (ECRuntime.BitString n)]
      [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)] (x : ECRuntime.BitString n) (r : ℝ),
      0 < r →
        ECRuntime.runtimeTailMass
            (ECRuntime.transitionTrajectoryMeasure
              (ECRuntime.onePlusOneTransition (ECRuntime.standardMutationRate n) fun z =>
                ECRuntime.linearFitness w z + offset)
              ⋯ x)
            (ECRuntime.transitionTrajectoryFirstHittingTime
              (ECRuntime.finiteGlobalMaximizers fun z => ECRuntime.linearFitness w z + offset) x)
            (ENNReal.ofReal (Real.exp 1 * ↑n * (Real.log ↑n + 1 + r) + 1)) ≤
          ENNReal.ofReal (Real.exp (-r)) -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p < 1 →
      ∀ (w : Fin n → ℝ),
        (∀ (i : Fin n), w i ≠ 0) →
          ∀ (b : ℝ),
            ENNReal.ofReal ((1 - 1 / 2 ^ n) / p) ≤
              (2 ^ n)⁻¹ *
                ∑ x,
                  ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => ECRuntime.linearFitness w y + b)
                    (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate


/-- info: @ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p ≤ 1 / 2 →
      ∀ (w : Fin n → ℝ),
        (∀ (i : Fin n), w i ≠ 0) →
          ∀ (b : ℝ),
            ENNReal.ofReal ((1 - 1 / 2 ^ n) / (1 - p) ^ n) ≤
              (2 ^ n)⁻¹ *
                ∑ x,
                  ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => ECRuntime.linearFitness w y + b)
                    (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival


/-- info: ECRuntime.onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean : ∀ (p : ℕ → ℝ),
  (∀ᶠ (n : ℕ) in Filter.atTop, 0 < p n ∧ p n < 1) →
    (∀ (C : ℝ), 0 < C → p =o[Filter.atTop] fun n => ↑n ^ (-C)) →
      ∀ (K D : ℝ),
        0 < K →
          0 < D →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (w : Fin n → ℝ),
                (∀ (i : Fin n), w i ≠ 0) →
                  ∀ (b : ℝ),
                    ENNReal.ofReal (K * ↑n ^ D) ≤
                      (2 ^ n)⁻¹ *
                        ∑ x,
                          ECRuntime.runtimeSup
                            (ECRuntime.onePlusOneTransition (p n) fun y => ECRuntime.linearFitness w y + b)
                            (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean


/-- info: ECRuntime.onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean : ∀ (p : ℕ → ℝ),
  (∀ᶠ (n : ℕ) in Filter.atTop, 0 < p n ∧ p n < 1) →
    Filter.Tendsto (fun n => ↑n * p n / Real.log ↑n) Filter.atTop Filter.atTop →
      ∀ (K D : ℝ),
        0 < K →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (w : Fin n → ℝ),
              (∀ (i : Fin n), w i ≠ 0) →
                ∀ (b : ℝ),
                  ENNReal.ofReal (K * ↑n ^ D) ≤
                    (2 ^ n)⁻¹ *
                      ∑ x,
                        ECRuntime.runtimeSup
                          (ECRuntime.onePlusOneTransition (p n) fun y => ECRuntime.linearFitness w y + b)
                          (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean


/-- info: @ECRuntime.minOneMaxSurvival_le_onePlusOne_target_survival : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (fitness : ECRuntime.BitString n → ℝ) (z : ECRuntime.BitString n) (t : ℕ) (x : ECRuntime.BitString n),
        ECRuntime.minOneMaxSurvival p t (ECRuntime.bitStringXor z x) ≤
          ECRuntime.finiteLevelSurvival (ECRuntime.onePlusOneTransition p fitness) {z}ᶜ t x -/
#guard_msgs in
#check @ECRuntime.minOneMaxSurvival_le_onePlusOne_target_survival


/-- info: @ECRuntime.minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 / 2 →
      ∀ (fitness : ECRuntime.BitString n → ℝ) (z : ECRuntime.BitString n),
        (2 ^ n)⁻¹ *
            ∑ x,
              ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => -↑(ECRuntime.oneCount y))
                {ECRuntime.allZeros n} x ≤
          (2 ^ n)⁻¹ * ∑ x, ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fitness) {z} x -/
#guard_msgs in
#check @ECRuntime.minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean


/-- info: @ECRuntime.minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime : ∀ {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
  (hpHalf : p ≤ 1 / 2),
  ∫⁻ (path : ℕ → ECRuntime.BitString n),
      ECRuntime.transitionTrajectoryFirstHittingTime {ECRuntime.allZeros n} (path 0)
        path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure (ECRuntime.minimumCountHistoryPolicy n) hp0 ⋯ 0 =
    (2 ^ n)⁻¹ *
      ∑ x,
        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => -↑(ECRuntime.oneCount y)) {ECRuntime.allZeros n}
          x -/
#guard_msgs in
#check @ECRuntime.minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime


/-- info: ECRuntime.onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower : ∀ (c theta : ℝ),
  0 < c →
    0 < theta →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (w : Fin n → ℝ),
          (∀ (i : Fin n), w i ≠ 0) →
            ∀ (b : ℝ),
              ENNReal.ofReal ((1 - theta) * (Real.exp c / c) * ↑n * Real.log ↑n) ≤
                (2 ^ n)⁻¹ *
                  ∑ x,
                    ECRuntime.runtimeSup
                      (ECRuntime.onePlusOneTransition (c / ↑n) fun y => ECRuntime.linearFitness w y + b)
                      (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower


/-- info: ECRuntime.mutationBased_uniformRate_eventual_optimalMeanLower : ∀ (B theta : ℝ) (k : ℕ),
  0 < B →
    0 < theta →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (p : ℝ) (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (π : ECRuntime.MutationHistoryParentPolicy n)
          (z : ECRuntime.BitString n) (m : ℕ),
          ↑(m + 1) ≤ B * ↑n ^ k →
            ENNReal.ofReal ((1 - theta) * Real.exp 1 * ↑n * Real.log ↑n) ≤
              ∫⁻ (path : ℕ → ECRuntime.BitString n),
                ECRuntime.transitionTrajectoryFirstHittingTime {z} (path 0)
                  path ∂ECRuntime.uniformHistoryMutationTrajectoryMeasure π ⋯ ⋯ m -/
#guard_msgs in
#check @ECRuntime.mutationBased_uniformRate_eventual_optimalMeanLower


/-- info: ECRuntime.onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower : ∀ (theta : ℝ),
  0 < theta →
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ (p : ℝ),
        0 < p →
          p < 1 →
            ∀ (w : Fin n → ℝ),
              (∀ (i : Fin n), w i ≠ 0) →
                ∀ (b : ℝ),
                  ENNReal.ofReal ((1 - theta) * Real.exp 1 * ↑n * Real.log ↑n) ≤
                    (2 ^ n)⁻¹ *
                      ∑ x,
                        ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p fun y => ECRuntime.linearFitness w y + b)
                          (ECRuntime.finiteGlobalMaximizers fun y => ECRuntime.linearFitness w y + b) x -/
#guard_msgs in
#check @ECRuntime.onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower

namespace ECRuntimeTest
open MeasureTheory
open ECRuntime ECRuntime.StaticUnaryUnbiasedMutation
open scoped BigOperators

/-- A nontrivial pair has the predicted probability under the actual law. -/
example :
    (independentBitLaw (n := 2) (1 / 2 : ℝ) (by norm_num) (by norm_num)).pairFlipMass
      (0 : Fin 2) (1 : Fin 2) = 1 / 4 := by
  rw [independentBitLaw_pairFlipMass _ _ _ _ _ (by decide)]
  norm_num

/-- A two-dimensional Bernoulli law has second factorial moment one half. -/
example :
    (independentBitLaw (n := 2) (1 / 2 : ℝ) (by norm_num) (by norm_num)).secondFactorialRadiusMoment =
      1 / 2 := by
  rw [independentBitLaw_secondFactorialRadiusMoment]
  norm_num

/-- Zero dimensions cause no hidden division or distinct-coordinate assumption. -/
example :
    (independentBitLaw (n := 0) (1 / 2 : ℝ) (by norm_num) (by norm_num)).secondFactorialRadiusMoment =
      0 := by
  rw [independentBitLaw_secondFactorialRadiusMoment]
  norm_num

/-- One dimension also has no ordered pair of distinct flipped coordinates. -/
example :
    (independentBitLaw (n := 1) (1 / 2 : ℝ) (by norm_num) (by norm_num)).secondFactorialRadiusMoment =
      0 := by
  rw [independentBitLaw_secondFactorialRadiusMoment]
  norm_num

/-- The asymptotic theorem applies to actual nonterminal positive-weight
instances, beyond a genuine finite-dimensional threshold. -/
example : ∃ n : ℕ, 2 ≤ n ∧
    runtimeSup (onePlusOneTransition (scaledMutationRate 1 n)
      (linearFitness (fun _ : Fin n => (1 : ℝ))))
      ({allOnes n} : Set (BitString n)) (allZeros n) ≤
      ENNReal.ofReal ((1 + (1 : ℝ)) * (Real.exp 1 / 1) *
        (n : ℝ) * Real.log (n : ℝ)) := by
  have h := wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales
    (c := 1) (ε := 1) (by norm_num) (by norm_num)
  obtain ⟨n, hn, hn2⟩ := (h.and (Filter.eventually_ge_atTop (2 : ℕ))).exists
  refine ⟨n, hn2, ?_⟩
  exact hn (fun _ : Fin n => (1 : ℝ))
    (by intro i; norm_num [PositiveLinearWeights])
    (by intro i j _; exact le_rfl) (allZeros n)

/-- At a genuine small mutation rate, the two one-bit CDF values differ. -/
example :
    finiteEventMass (mutationMaskWeight (1 / 4 : ℝ))
      (fun M : MutationMask 1 => oneCount (mutateWithMask (allOnes 1) M) ≤ 0) = 1 / 4 ∧
    finiteEventMass (mutationMaskWeight (1 / 4 : ℝ))
      (fun M : MutationMask 1 => oneCount (mutateWithMask (allZeros 1) M) ≤ 0) = 3 / 4 := by
  classical
  have hm : (Finset.univ : Finset (MutationMask 1)) = {∅, {0}} := by decide
  norm_num [finiteEventMass, Set.indicator_apply, hm, oneCount, Fin.sum_univ_succ,
    mutateWithMask, mutationMaskWeight, allOnes, allZeros, flipBit, bitValue]

/-- The actual-law theorem applies beyond the equal-distribution endpoint. -/
example :
    finiteEventMass (mutationMaskWeight (1 / 4 : ℝ))
      (fun M : MutationMask 1 => oneCount (mutateWithMask (allOnes 1) M) ≤ 0) ≤
    finiteEventMass (mutationMaskWeight (1 / 4 : ℝ))
      (fun M : MutationMask 1 => oneCount (mutateWithMask (allZeros 1) M) ≤ 0) := by
  exact independentBitMutation_oneCount_cdf_antitone (by norm_num) (by norm_num)
    (allZeros 1) (allOnes 1) (by simp) 0

/-- Zero mutation and unbiased resampling are both included in the statement. -/
example (p : ℝ) (hp : p = 0 ∨ p = 1 / 2) :
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask 2 => oneCount (mutateWithMask (allOnes 2) M) ≤ 1) ≤
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask 2 => oneCount (mutateWithMask (allZeros 2) M) ≤ 1) := by
  rcases hp with rfl | rfl <;>
    exact independentBitMutation_oneCount_cdf_antitone (by norm_num) (by norm_num)
      (allZeros 2) (allOnes 2) (by simp) 1

/-- An order-sensitive selector that always mutates the last queried parent. -/
private def lastQueryPolicy (n : ℕ) : MutationHistoryParentPolicy n where
  weight := fun {m} _h i => if i = Fin.last m then 1 else 0
  nonneg := by
    intro m h i
    split <;> norm_num
  sum_eq_one := by
    intro m h
    simp

/-- A history of two distinct nonoptimal source-normalized parents. -/
private def twoNonoptimalParents : Fin 2 → BitString 2 :=
  ![![true, false], ![true, true]]

/-- The lawful policy selects the worse parent, so best-parent selection is
not smuggled into the policy definition. -/
example :
    (lastQueryPolicy 2).weight twoNonoptimalParents (1 : Fin 2) = 1 ∧
    oneCount (twoNonoptimalParents 0) = 1 ∧
    oneCount (twoNonoptimalParents 1) = 2 := by
  refine ⟨by rfl, ?_, ?_⟩
  · change (∑ i : Fin 2, bitValue (![true, false] i)) = 1
    rw [Fin.sum_univ_two]
    rfl
  · change (∑ i : Fin 2, bitValue (![true, true] i)) = 2
    rw [Fin.sum_univ_two]
    rfl

/-- Minimality is proved for the actual constructed index in this history. -/
example :
    oneCount (twoNonoptimalParents (historyMinimumCountIndex twoNonoptimalParents)) ≤ 1 := by
  have hc : oneCount (twoNonoptimalParents 0) = 1 := by
    change (∑ i : Fin 2, bitValue (![true, false] i)) = 1
    rw [Fin.sum_univ_two]
    rfl
  have h := historyMinimumCountIndex_minimal twoNonoptimalParents (0 : Fin 2)
  rw [hc] at h
  exact h

/-- The actual adverse-parent offspring mixture is normalized. -/
example : (∑ y : BitString 2,
    historyMutationOffspringWeight (lastQueryPolicy 2) (1 / 4)
      twoNonoptimalParents y) = 1 :=
  (historyMutationOffspringWeight_isProbabilityRow (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    twoNonoptimalParents).2

/-- The unconditional CDF comparison covers this adverse historical choice. -/
example :
    finiteEventMass (historyMutationOffspringWeight (lastQueryPolicy 2) (1 / 4)
      twoNonoptimalParents) (fun y : BitString 2 => oneCount y ≤ 0) ≤
    finiteEventMass (mutationMaskWeight (1 / 4 : ℝ)) (fun M : MutationMask 2 =>
      oneCount (mutateWithMask
        (twoNonoptimalParents (historyMinimumCountIndex twoNonoptimalParents)) M) ≤ 0) :=
  historySelectedMutation_oneCount_cdf_le_minimum (lastQueryPolicy 2)
    (by norm_num) (by norm_num) twoNonoptimalParents 0

/-- Actual multi-step comparator survival is monotone between distinct
nonoptimal parents, not merely between an optimum and a nonoptimum. -/
example : minOneMaxSurvival (1 / 4) 3 (twoNonoptimalParents 0) ≤
    minOneMaxSurvival (1 / 4) 3 (twoNonoptimalParents 1) := by
  apply minOneMaxSurvival_count_mono (by norm_num) (by norm_num)
  change (∑ i : Fin 2, bitValue (![true, false] i)) ≤
    ∑ i : Fin 2, bitValue (![true, true] i)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  decide

/-- Two additional mutations of a policy choosing an adverse historical parent
instantiate the actual multi-step comparison. -/
example : minOneMaxSurvival (1 / 4) 2
    (twoNonoptimalParents (historyMinimumCountIndex twoNonoptimalParents)) ≤
    historyMutationAvoidance (lastQueryPolicy 2) (1 / 4) 2 twoNonoptimalParents :=
  minOneMaxSurvival_le_historyMutationAvoidance (by norm_num) (by norm_num)
    (lastQueryPolicy 2) 2 twoNonoptimalParents

/-- An earlier optimum remains visible even when the last query is nonoptimal;
no deterministic initialization-time shift can erase such an early hit. -/
example (p : ℝ) (t : ℕ) : historyMutationAvoidance (lastQueryPolicy 2) p t
    (![allZeros 2, allOnes 2] : Fin 2 → BitString 2) = 0 := by
  let h : Fin 2 → BitString 2 := ![allZeros 2, allOnes 2]
  have hmin : oneCount (h (historyMinimumCountIndex h)) = 0 := by
    have hh := historyMinimumCountIndex_minimal h (0 : Fin 2)
    have hz : oneCount (h 0) = 0 := by simp [h]
    rw [hz] at hh
    omega
  change historyMutationAvoidance (lastQueryPolicy 2) p t h = 0
  cases t <;> simp [historyMutationAvoidance, hmin]

/-- The actual multi-step trajectory comparison applies to an adverse selector
and a genuine prefix of distinct nonoptimal queries. -/
example : ENNReal.ofReal (minOneMaxSurvival (1 / 4) 2
    (twoNonoptimalParents (historyMinimumCountIndex twoNonoptimalParents))) ≤
    historyMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      twoNonoptimalParents (historyMutationAvoidanceEvent 2 3) :=
  minOneMaxSurvival_le_historyMutationTrajectory_avoidance (lastQueryPolicy 2)
    (by norm_num) (by norm_num) (by norm_num) 2 twoNonoptimalParents

/-- The infinite history-query law is normalized, not a finite recursion surrogate. -/
example : historyMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    twoNonoptimalParents Set.univ = 1 := MeasureTheory.measure_univ

/-- A zero in the supplied prefix makes the actual trajectory cylinder empty
almost surely, even when the final supplied query is nonoptimal. -/
example (t : ℕ) : historyMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (![allZeros 2, allOnes 2] : Fin 2 → BitString 2)
      (historyMutationAvoidanceEvent 2 (1 + t)) = 0 := by
  rw [historyMutationTrajectoryMeasure_avoidance]
  let h : Fin 2 → BitString 2 := ![allZeros 2, allOnes 2]
  have hmin : oneCount (h (historyMinimumCountIndex h)) = 0 := by
    have hh := historyMinimumCountIndex_minimal h (0 : Fin 2)
    have hz : oneCount (h 0) = 0 := by simp [h]
    rw [hz] at hh
    omega
  change ENNReal.ofReal (historyMutationAvoidance (lastQueryPolicy 2) (1 / 4) t h) = 0
  cases t <;> simp [historyMutationAvoidance, hmin]

/-- The actual uniform-initialized infinite query law has probability one. -/
example : uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    1 Set.univ = 1 := MeasureTheory.measure_univ

/-- The comparator is actual elitist OneMax avoidance from the best prefix query. -/
example : historyMutationAvoidance (minimumCountHistoryPolicy 2) (1 / 4) 2 twoNonoptimalParents =
    minOneMaxSurvival (1 / 4) 2
      (twoNonoptimalParents (historyMinimumCountIndex twoNonoptimalParents)) :=
  historyMutationAvoidance_minimumCountPolicy (by norm_num) (by norm_num) 2 twoNonoptimalParents

/-- Shared initialization comparison covers multiple later mutations. -/
example : uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    1 (historyMutationAvoidanceEvent 2 4) ≤
    uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      1 (historyMutationAvoidanceEvent 2 4) :=
  uniformHistoryMutationTrajectory_avoidance_comparison (lastQueryPolicy 2)
    (by norm_num) (by norm_num) (by norm_num) 1 4

/-- The comparison also includes horizons inside the initialization prefix. -/
example : uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    1 (historyMutationAvoidanceEvent 2 0) ≤
    uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      1 (historyMutationAvoidanceEvent 2 0) :=
  uniformHistoryMutationTrajectory_avoidance_comparison (lastQueryPolicy 2)
    (by norm_num) (by norm_num) (by norm_num) 1 0

/-- Target translation preserves the complete actual offspring row of an adverse selector. -/
example : historyMutationOffspringWeight
    (xorHistoryMutationPolicy (![false, true] : BitString 2) (lastQueryPolicy 2)) (1 / 4)
    (fun j => bitStringXor (![false, true] : BitString 2) (twoNonoptimalParents j))
    (bitStringXor (![false, true] : BitString 2) (allZeros 2)) =
    historyMutationOffspringWeight (lastQueryPolicy 2) (1 / 4) twoNonoptimalParents (allZeros 2) :=
  historyMutationOffspringWeight_xor (lastQueryPolicy 2) _ _ _ _

/-- Actual nonzero-target avoidance transports through more than one mutation. -/
example : historyMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) twoNonoptimalParents
    (historyMutationTargetAvoidanceEvent (![false, true] : BitString 2) 3) =
    historyMutationTrajectoryMeasure
      (xorHistoryMutationPolicy (![false, true] : BitString 2) (lastQueryPolicy 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (fun j => bitStringXor (![false, true] : BitString 2) (twoNonoptimalParents j))
      (historyMutationAvoidanceEvent 2 3) :=
  historyMutationTrajectory_avoidance_xor (lastQueryPolicy 2) _
    (by norm_num) (by norm_num) twoNonoptimalParents 3

/-- The initialized comparison treats a nonzero target and later query horizon. -/
example : uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1
    (historyMutationAvoidanceEvent 2 5) ≤
    uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1
      (historyMutationTargetAvoidanceEvent (![false, true] : BitString 2) 5) :=
  uniformHistoryMutationTrajectory_arbitraryTarget_comparison (lastQueryPolicy 2) _
    (by norm_num) (by norm_num) (by norm_num) 1 5

/-- A nonzero target already queried during initialization remains visible. -/
example : historyMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (![![false, true], allOnes 2] : Fin 2 → BitString 2)
    (historyMutationTargetAvoidanceEvent (![false, true] : BitString 2) 0) = 0 := by
  let A : Set ((i : Finset.Iic 0) → BitString 2) := {H | ∀ i, H i ≠ (![false, true] : BitString 2)}
  have hs : MeasurableSet A := A.to_countable.measurableSet
  change historyMutationTrajectoryMeasure (lastQueryPolicy 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (![![false, true], allOnes 2] : Fin 2 → BitString 2) (Preorder.frestrictLe 0 ⁻¹' A) = 0
  rw [← MeasureTheory.Measure.map_apply
    (Preorder.measurable_frestrictLe (X := fun _ : ℕ => BitString 2) 0) hs,
    historyMutationTrajectoryMeasure_map_prefix _ _ _ _ (by decide : 0 ≤ 1)]
  have hn : (fun i : Finset.Iic 0 =>
      (![![false, true], allOnes 2] : Fin 2 → BitString 2)
        ⟨i.val, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp i.property) (by decide : 0 ≤ 1))⟩) ∉ A := by
    intro hall
    exact hall ⟨0, by simp⟩ rfl
  simp [hn]

/-- A target at query zero costs one actual evaluation. -/
example : historyMutationTargetEvaluationCount (allOnes 2) (fun _ => allOnes 2) = 1 := by
  have hh : ∃ k : ℕ, (fun _ : ℕ => allOnes 2) k = allOnes 2 := ⟨0, rfl⟩
  rw [historyMutationTargetEvaluationCount_eq_find, dif_pos hh]
  have hf : Nat.find hh = 0 := (Nat.find_eq_zero hh).mpr rfl
  rw [hf]
  norm_num

/-- Never hitting a distinct target gives infinite evaluation count. -/
example : historyMutationTargetEvaluationCount (allOnes 1) (fun _ => allZeros 1) = ⊤ := by
  rw [historyMutationTargetEvaluationCount_eq_find, dif_neg]
  rintro ⟨k, hk⟩
  have hfalse : (false : Bool) = true := congrFun hk (0 : Fin 1)
  cases hfalse

/-- The first nonzero strict threshold is avoidance through query zero. -/
example : runtimeTailEvent (historyMutationTargetEvaluationCount (![false, true] : BitString 2)) 1 =
    historyMutationTargetAvoidanceEvent (![false, true] : BitString 2) 0 := by
  simpa using runtimeTailEvent_historyMutationTargetEvaluationCount_succ (![false, true] : BitString 2) 0

/-- The actual initialized runtime comparison holds at every extended threshold. -/
example : StochasticallyDominated
    (uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1)
    (historyMutationTargetEvaluationCount (allZeros 2))
    (uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1)
    (historyMutationTargetEvaluationCount (![false, true] : BitString 2)) :=
  uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated (lastQueryPolicy 2) _
    (by norm_num) (by norm_num) (by norm_num) 1

open scoped Classical

/-- The journal's literal index is zero when the initial query is optimal. -/
example : transitionTrajectoryFirstHittingTime ({allOnes 1} : Set (BitString 1))
    (allOnes 1) (fun _ => allOnes 1) = 0 := by
  have hh : ∃ k : ℕ, transitionTrajectoryState (allOnes 1) (fun _ => allOnes 1) k ∈
      ({allOnes 1} : Set (BitString 1)) := ⟨0, rfl⟩
  unfold transitionTrajectoryFirstHittingTime
  rw [dif_pos hh]
  have hf : Nat.find hh = 0 := (Nat.find_eq_zero hh).mpr rfl
  rw [hf]
  simp

/-- The literal source query-index stochastic order holds for a nonzero optimum. -/
example : StochasticallyDominated
    (uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1)
    (fun path : ℕ → BitString 2 => transitionTrajectoryFirstHittingTime
      ({allZeros 2} : Set (BitString 2)) (path 0) path)
    (uniformHistoryMutationTrajectoryMeasure (lastQueryPolicy 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1)
    (fun path : ℕ → BitString 2 => transitionTrajectoryFirstHittingTime
      ({![false, true]} : Set (BitString 2)) (path 0) path) :=
  uniformHistoryMutationTargetQueryIndex_stochasticallyDominated (lastQueryPolicy 2) _
    (by norm_num) (by norm_num) (by norm_num) 1

/-- Mixed blocks retain the actual detrimental-flip and untouched probabilities. -/
example : (∑ M : MutationMask 3,
    if ({1} : MutationMask 3) ⊆ M ∧ Disjoint ({2} : MutationMask 3) M then
      mutationMaskWeight (1 / 2) M *
        (Nat.choose ((({0} : MutationMask 3) ∩ M).card) 1 : ℝ) else 0) = 1 / 8 := by
  have h := independentBitMask_mixedSubsetMoment (1 / 2) ({0} : MutationMask 3)
    {1} {2} (by decide) (by decide) (by decide) 1
  exact h.trans (by norm_num)

/-- A moment larger than the beneficial block vanishes, even with fixed patterns. -/
example : (∑ M : MutationMask 3,
    if ({1} : MutationMask 3) ⊆ M ∧ Disjoint ({2} : MutationMask 3) M then
      mutationMaskWeight (1 / 2) M *
        (Nat.choose ((({0} : MutationMask 3) ∩ M).card) 2 : ℝ) else 0) = 0 := by
  have h := independentBitMask_mixedSubsetMoment (1 / 2) ({0} : MutationMask 3)
    {1} {2} (by decide) (by decide) (by decide) 2
  exact h.trans (by norm_num)

/-- The published drift cap applies to a genuine interior count and mutation rate. -/
example : (∑ y : BitString 2,
    onePlusOneTransition (1 / 2) (fun z : BitString 2 => -(oneCount z : ℝ))
      (![true, false] : BitString 2) y *
      ((oneCount (![true, false] : BitString 2) : ℝ) - (oneCount y : ℝ))) ≤ 1 / 2 := by
  have h := (minOneMax_expectedProgress_le_witt (p := 1 / 2)
    (by norm_num) (by norm_num) (![true, false] : BitString 2)).2
  have hc : oneCount (![true, false] : BitString 2) = 1 := by decide
  exact h.trans (by rw [hc]; norm_num)

/-- The full-count endpoint has exponent zero and cap n*p. -/
example : (∑ y : BitString 2,
    onePlusOneTransition (1 / 2) (fun z : BitString 2 => -(oneCount z : ℝ)) (allOnes 2) y *
      ((oneCount (allOnes 2) : ℝ) - (oneCount y : ℝ))) ≤ 1 := by
  have h := (minOneMax_expectedProgress_le_witt (p := 1 / 2)
    (by norm_num) (by norm_num) (allOnes 2)).2
  exact h.trans (by norm_num [oneCount, bitValue, allOnes, Fin.sum_univ_succ])

/-- Zero dimension remains a valid boundary of the actual-kernel statement. -/
example : (∑ y : BitString 0,
    onePlusOneTransition (1 / 2) (fun z : BitString 0 => -(oneCount z : ℝ)) (allZeros 0) y *
      ((oneCount (allZeros 0) : ℝ) - (oneCount y : ℝ))) ≤ 0 := by
  have h := (minOneMax_expectedProgress_le_witt (p := 1 / 2)
    (by norm_num) (by norm_num) (allZeros 0)).2
  exact h.trans (by norm_num [oneCount])

/-- Radius zero has the correct unit mass bound. -/
example : finiteEventMass (mutationMaskWeight (1 / 2))
    (fun M : MutationMask 3 => 0 ≤ M.card) ≤ 1 := by
  have h := independentBitMask_card_tail_le (n := 3) (p := 1 / 2) (by norm_num) (by norm_num) 0
  exact h.trans (by norm_num)

/-- Impossible radii give a zero bound, rather than an asymptotic estimate. -/
example : finiteEventMass (mutationMaskWeight (1 / 2))
    (fun M : MutationMask 3 => 4 ≤ M.card) ≤ 0 := by
  have h := independentBitMask_card_tail_le (n := 3) (p := 1 / 2) (by norm_num) (by norm_num) 4
  exact h.trans (by norm_num)

/-- A tiny positive rate retains the p factor in the actual selected-kernel bound. -/
example : finiteEventMass
    (onePlusOneTransition (1 / 1000) (fun z : BitString 3 => -(oneCount z : ℝ)) (allOnes 3))
    (fun y => 2 ≤ oneCount (allOnes 3) - oneCount y) ≤ 9 / 2000000 := by
  have h := minOneMax_largeDecrease_mass_le (p := 1 / 1000)
    (by norm_num) (by norm_num) (allOnes 3) 2 (by decide)
  exact h.trans (by norm_num)

/-- Zero mutation rate gives no positive selected decrease. -/
example : finiteEventMass
    (onePlusOneTransition 0 (fun z : BitString 2 => -(oneCount z : ℝ)) (allOnes 2))
    (fun y => 1 ≤ oneCount (allOnes 2) - oneCount y) ≤ 0 := by
  have h := minOneMax_largeDecrease_mass_le (p := 0)
    (by norm_num) (by norm_num) (allOnes 2) 1 (by decide)
  exact h.trans (by norm_num)

/-- Zero-dimensional selected tails vanish even at mutation rate one. -/
example : finiteEventMass
    (onePlusOneTransition 1 (fun z : BitString 0 => -(oneCount z : ℝ)) (allOnes 0))
    (fun y => 1 ≤ oneCount (allOnes 0) - oneCount y) ≤ 0 := by
  have h := minOneMax_largeDecrease_mass_le (p := 1)
    (by norm_num) (by norm_num) (allOnes 0) 1 (by decide)
  exact h.trans (by norm_num)

/-- The logarithmic source threshold is exactly the scaled max-rate threshold. -/
example (n : ℕ) (hn : 0 < n) (p : ℝ) :
    max ((n : ℝ) * p) 1 = (n : ℝ) * max p (1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  rw [mul_max_of_nonneg p (1 / (n : ℝ)) (Nat.cast_nonneg n), hc]

/-- The eventual calibration has genuine eligible states at the standard rate. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    finiteEventMass
      (onePlusOneTransition (1 / (n : ℝ)) (fun z : BitString n => -(oneCount z : ℝ)) (allOnes n))
      (fun y : BitString n => ⌊(oneCount (allOnes n) : ℝ) / Real.log (n : ℝ)⌋₊ + 1 ≤
        oneCount (allOnes n) - oneCount y) ≤
      (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n / (n : ℝ) ^ 3 := by
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  have hsize : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) := by
    filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1)] with n h
    change ‖Real.log (n : ℝ) ^ 2‖ ≤ (1 : ℝ) * ‖(n : ℝ)‖ at h
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
      abs_of_nonneg hn0, one_mul] using h
  filter_upwards [minOneMax_largeDecrease_eventually_le_rateFailurePower, hsize,
    Filter.eventually_ge_atTop (2 : ℕ)] with n hcal hsize hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 1 / (n : ℝ) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ hN (by norm_num : (0 : ℝ) < 2)).2
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa only [one_mul] using hn2
  have hc : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hN.ne']
  apply hcal (1 / (n : ℝ)) (by positivity) hp (allOnes n)
  rw [hc, max_self, one_mul, oneCount_allOnes]
  exact hsize

/-- The relative-drift interval contains a genuine nonoptimal parent. -/
example : let x : BitString 2 := mutateWithMask (allZeros 2) ({0} : MutationMask 2)
    (∑ y : BitString 2,
      onePlusOneTransition (1 / 4) (fun z : BitString 2 => -(oneCount z : ℝ)) x y *
        ((oneCount x : ℝ) - (oneCount y : ℝ))) ≤
      (oneCount x : ℝ) * (1 / 4) * (1 - (1 / 4)) ^ 2 *
        Real.exp (3 / Real.log (2 : ℝ)) := by
  let x : BitString 2 := mutateWithMask (allZeros 2) ({0} : MutationMask 2)
  have hx : oneCount x = 1 := by
    simpa [x] using oneCount_mutate_single_of_false (allZeros 2) (0 : Fin 2) (by rfl)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hupper : oneCount x ≤ ⌊(2 : ℝ) /
      (2 * (max ((2 : ℝ) * (1 / 4)) 1) ^ 2 * Real.log (2 : ℝ))⌋₊ := by
    rw [hx]
    apply (Nat.one_le_floor_iff _).2
    rw [show max ((2 : ℝ) * (1 / 4)) 1 = 1 by norm_num]
    norm_num only [one_pow, mul_one]
    apply (le_div_iff₀ (show 0 < 2 * Real.log (2 : ℝ) by positivity)).2
    nlinarith only [hlog2le]
  exact minOneMax_expectedProgress_le_uniformRelative (by decide)
    (by norm_num) (by norm_num) hlog2 x (by rw [hx]; norm_num) hupper

/-- The eventual lower theorem has actual states of positive potential log2. -/
example : ∀ᶠ n : ℕ in Filter.atTop, ∃ x : BitString n,
    0 < minOneMaxSourceLogPotential (1 / (n : ℝ)) x ∧
    minOneMaxSourceLogPotential (1 / (n : ℝ)) x = Real.log 2 ∧
    ENNReal.ofReal (minOneMaxSourceLogPotential (1 / (n : ℝ)) x /
      ((1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ) ^ 3))) ≤
      runtimeSup (onePlusOneTransition (1 / (n : ℝ))
        (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} x := by
  have h3 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 3 / (n : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hh := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
    have ht := hh.comp (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
    exact ht
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa [Function.comp_def] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto
          (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  have hlogev : ∀ᶠ n : ℕ in Filter.atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (1 : ℝ))
  filter_upwards [h3.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hlogev, Filter.eventually_ge_atTop (2 : ℕ),
    minOneMaxSourceLogPotential_eventual_runtimeLower] with n h3small h1small hlog hn hruntime
  let N : ℝ := n
  let L : ℝ := Real.log N
  let ell : ℕ := ⌈L ^ 2⌉₊
  let k : ℕ := 2 * ell
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hL : 0 < L := lt_trans (by norm_num) hlog
  have h2L : 0 < 2 * L := by positivity
  have hbudget : 4 * L * (L ^ 2 + 1) ≤ N := by
    have hh3 : L ^ 3 < (1 / 8 : ℝ) * N := (div_lt_iff₀ hN).1 h3small
    have hh1 : L < (1 / 8 : ℝ) * N := (div_lt_iff₀ hN).1 h1small
    nlinarith only [hh3, hh1]
  have hell : 1 ≤ ell := Nat.one_le_ceil_iff.mpr (pow_pos hL 2)
  have hellpos : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hellk : ell < k := by dsimp only [k]; omega
  have hellbound : (ell : ℝ) < L ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg L)
  have hkcast : (k : ℝ) = 2 * (ell : ℝ) := by simp [k]
  have hkreal : (k : ℝ) ≤ N / (2 * L) := by
    apply (le_div_iff₀ h2L).2
    rw [hkcast]
    have hh := mul_le_mul_of_nonneg_left hellbound.le (show 0 ≤ 4 * L by positivity)
    nlinarith only [hh, hbudget]
  have hkU : k ≤ ⌊N / (2 * L)⌋₊ :=
    (Nat.le_floor_iff (div_nonneg hN.le h2L.le)).2 hkreal
  have hquot : N / (2 * L) ≤ N := by
    apply (div_le_iff₀ h2L).2
    have hh := mul_nonneg hN.le (show 0 ≤ 2 * L - 1 by linarith)
    nlinarith only [hh]
  have hkn : k ≤ n := by
    have hh : (k : ℝ) ≤ (n : ℝ) := hkreal.trans hquot
    exact_mod_cast hh
  obtain ⟨M, _hM, hMk⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : MutationMask n)) (n := k) (by simpa using hkn)
  let x : BitString n := mutateWithMask (allZeros n) M
  have hx : oneCount x = k := by
    calc
      oneCount x = ∑ j : Fin n, if j ∈ M then (1 : ℕ) else 0 := by
        unfold oneCount
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ M <;> simp [x, mutateWithMask, allZeros, hj, flipBit, bitValue]
      _ = M.card := by rw [Finset.sum_ite_mem_eq]; simp
      _ = k := hMk
  have hprod : N * (1 / N) = 1 := by field_simp [hN.ne']
  have hA : max (N * (1 / N)) 1 = 1 := by rw [hprod]; simp
  have hVlog : minOneMaxSourceLogPotential (1 / N) x = Real.log 2 := by
    change (if ⌈max (N * (1 / N)) 1 * L ^ 2⌉₊ < oneCount x ∧
        oneCount x ≤ ⌊N / (2 * (max (N * (1 / N)) 1) ^ 2 * L)⌋₊ then
      Real.log ((oneCount x : ℝ) / (⌈max (N * (1 / N)) 1 * L ^ 2⌉₊ : ℝ)) else 0) = Real.log 2
    rw [hA]
    norm_num only [one_mul, one_pow, mul_one]
    change (if ell < oneCount x ∧ oneCount x ≤ ⌊N / (2 * L)⌋₊ then
      Real.log ((oneCount x : ℝ) / (ell : ℝ)) else 0) = Real.log 2
    rw [hx, if_pos ⟨hellk, hkU⟩, hkcast]
    congr 1
    field_simp [hellpos.ne']
  have hVpos : 0 < minOneMaxSourceLogPotential (1 / N) x := by
    rw [hVlog]
    exact Real.log_pos (by norm_num)
  have hp0 : 0 < 1 / N := div_pos (by norm_num) hN
  have hpHalf : 1 / N ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hN).2
    nlinarith only [hN2]
  exact ⟨x, hVpos, hVlog, hruntime (1 / N) hp0 hpHalf x⟩

/-- Standard-rate interval, with no assumed separation. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := 1 / (n : ℝ)
    let ell := ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
    let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
    1 ≤ ell ∧ ell < U ∧ U ≤ n ∧
      min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8 ≤ Real.log ((U : ℝ) / (ell : ℝ)) := by
  filter_upwards [minOneMaxSourceInterval_eventual 1 (1 / 6) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (1 : ℕ)] with n h hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNpos : 0 < (n : ℝ) := by linarith
  have hp : 1 / (n : ℝ) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 6) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN
      (show (-1 : ℝ) ≤ -(2 / 3 : ℝ) - 1 / 6 by norm_num)
    simpa only [Real.rpow_neg_one, one_div, one_mul] using hh
  exact h _ (div_pos (by norm_num) hNpos) hp

/-- Source envelope with growing np and no interval oracle. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    let ell := ⌈max ((n : ℝ) * p) 1 * Real.log (n : ℝ) ^ 2⌉₊
    let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
    1 ≤ ell ∧ ell < U ∧ U ≤ n ∧
      min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8 ≤ Real.log ((U : ℝ) / (ell : ℝ)) := by
  filter_upwards [minOneMaxSourceInterval_eventual 1 (1 / 12) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (1 : ℕ)] with n h hn
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num, one_mul]
  exact h _ (Real.rpow_pos_of_pos hNpos _) hp

/-- The new high-start theorem gives a positive bound at the all-one start,
where the clipped potential itself is zero. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let M := Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    0 < M ∧ ENNReal.ofReal (M /
      ((1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ) ^ 3))) ≤
      runtimeSup (onePlusOneTransition (1 / (n : ℝ))
        (fun z : BitString n => -(oneCount z : ℝ))) {allZeros n} (allOnes n) := by
  have hLog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog
  have hInv := tendsto_inv_atTop_zero.comp hLog
  have hlim : Filter.Tendsto (fun n : ℕ =>
      3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        Real.log 8 * (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using
      (hLL.const_mul 3).add (hInv.const_mul (Real.log 8))
  have hRatio : Filter.Tendsto (fun n : ℕ =>
      (3 * Real.log (Real.log (n : ℝ)) + Real.log 8) / Real.log (n : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
    apply hlim.congr
    intro n
    ring
  filter_upwards [minOneMaxSource_highStart_eventual_runtimeLower 1 (1 / 6) (by norm_num) (by norm_num),
    minOneMaxSourceInterval_eventual 1 (1 / 6) (by norm_num) (by norm_num),
    hRatio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hLog.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hs hsmall hlog hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNpos : 0 < (n : ℝ) := by linarith
  have hL : 0 < Real.log (n : ℝ) := by linarith
  have hM : 0 < Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - Real.log 8 := by
    have hh := (div_lt_iff₀ hL).1 hsmall
    linarith
  have hp : 1 / (n : ℝ) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 6) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN
      (show (-1 : ℝ) ≤ -(2 / 3 : ℝ) - 1 / 6 by norm_num)
    simpa only [Real.rpow_neg_one, one_div, one_mul] using hh
  have hp0 : 0 < 1 / (n : ℝ) := div_pos (by norm_num) hNpos
  have hU := (hs (1 / (n : ℝ)) hp0 hp).2.2.1
  have hbound := h (1 / (n : ℝ)) hp0 hp (allOnes n)
    (by simpa only [oneCount_allOnes] using hU)
  have hid : 1 / ((1 / (n : ℝ)) ^ 3 * (n : ℝ) ^ 2) = (n : ℝ) := by field_simp [hNpos.ne']
  refine ⟨hM, ?_⟩
  simpa only [hid, min_self] using hbound

/-- A larger source mutation scale also transfers the certificate above U. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
      3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    ENNReal.ofReal (M / (p * (1 - p) ^ n *
      (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
        Real.log (n : ℝ) / (n : ℝ) ^ 3))) ≤
      runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
        {allZeros n} (allOnes n) := by
  filter_upwards [minOneMaxSource_highStart_eventual_runtimeLower 1 (1 / 12) (by norm_num) (by norm_num),
    minOneMaxSourceInterval_eventual 1 (1 / 12) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (1 : ℕ)] with n h hs hn
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 < (n : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num, one_mul]
  exact h _ hp0 hp (allOnes n) (by simpa only [oneCount_allOnes] using (hs _ hp0 hp).2.2.1)

/-- The reused count/actual-optimum correspondence includes the empty dimension. -/
example : oneCount (allZeros 0) = 0 := (oneCount_zero_iff_point (allZeros 0)).2 rfl

/-- Two iid samples at n16 give a genuinely subunit failure bound. -/
example :
    (∑ h : Fin 2 → BitString 16,
      if oneCount (h (historyMinimumCountIndex h)) < 4 then (1 : ℝ) else 0) /
        (Fintype.card (Fin 2 → BitString 16) : ℝ) ≤
      2 * Real.exp (-2) ∧ 2 * Real.exp (-2) < 1 := by
  constructor
  · simpa only [Nat.reduceAdd, Nat.cast_ofNat, show -(16 : ℝ) / 8 = -2 by norm_num] using
      uniformHistoryMinimumCount_lowerTail_le (m := 1) (U := 4) (by norm_num : 0 < 16) (by norm_num)
  · rw [Real.exp_neg]
    apply (mul_inv_lt_iff₀ (Real.exp_pos 2)).2
    have hh := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith

/-- Polynomially many iid samples concentrate at the standard-rate source cut. -/
example : Filter.Tendsto (fun n : ℕ =>
    let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * (1 / (n : ℝ))) 1) ^ 2 * Real.log (n : ℝ))⌋₊
    (∑ h : Fin (n ^ 2 + 1) → BitString n,
      if oneCount (h (historyMinimumCountIndex h)) < U then (1 : ℝ) else 0) /
        (Fintype.card (Fin (n ^ 2 + 1) → BitString n) : ℝ)) Filter.atTop (nhds 0) := by
  apply uniformHistoryMinimumCount_source_lowerTail_tendsto
    (m := fun n => n ^ 2) (p := fun n => 1 / (n : ℝ)) 2 2
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  nlinarith

/-- The concentration theorem needs no lower mutation-rate bound, even for
an exponentially small rate and a cubic initialization budget. -/
example : Filter.Tendsto (fun n : ℕ =>
    let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) 1) ^ 2 * Real.log (n : ℝ))⌋₊
    (∑ h : Fin (n ^ 3 + 1) → BitString n,
      if oneCount (h (historyMinimumCountIndex h)) < U then (1 : ℝ) else 0) /
        (Fintype.card (Fin (n ^ 3 + 1) → BitString n) : ℝ)) Filter.atTop (nhds 0) := by
  apply uniformHistoryMinimumCount_source_lowerTail_tendsto
    (m := fun n => n ^ 3) (p := fun n => Real.exp (-(n : ℝ) ^ 2)) 2 3
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hN
  push_cast
  linarith

/-- A single actual uniform sample inherits a positive standard-rate bound. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let M := Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    0 < M ∧ 0 < 1 - Real.exp (-(n : ℝ) / 8) ∧
    ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 8)) *
      ENNReal.ofReal (M / ((1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ) ^ 3))) ≤
      (Fintype.card (Fin 1 → BitString n) : ENNReal)⁻¹ *
        ∑ h : Fin 1 → BitString n,
          runtimeSup (onePlusOneTransition (1 / (n : ℝ)) (fun z : BitString n => -(oneCount z : ℝ)))
            {allZeros n} (h (historyMinimumCountIndex h)) := by
  have hLog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog
  have hInv := tendsto_inv_atTop_zero.comp hLog
  have hlim : Filter.Tendsto (fun n : ℕ =>
      3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        Real.log 8 * (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using
      (hLL.const_mul 3).add (hInv.const_mul (Real.log 8))
  filter_upwards [minOneMaxSource_uniformInitialization_eventual_runtimeLower
    1 (1 / 6) (by norm_num) (by norm_num),
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hLog.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hs hl hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNp : 0 < (n : ℝ) := by linarith
  have hLp : 0 < Real.log (n : ℝ) := by linarith
  have hratio : (3 * Real.log (Real.log (n : ℝ)) + Real.log 8) / Real.log (n : ℝ) < 1 / 2 := by
    convert hs using 1
    all_goals first | rfl | ring
  have hM : 0 < Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - Real.log 8 := by
    have hh := (div_lt_iff₀ hLp).1 hratio
    linarith
  have hp : 1 / (n : ℝ) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 6) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN (show (-1 : ℝ) ≤ -(2 / 3 : ℝ) - 1 / 6 by norm_num)
    simpa only [Real.rpow_neg_one, one_div, one_mul] using hh
  have hbound := h (1 / (n : ℝ)) (by positivity) hp 0
  have hid : 1 / ((1 / (n : ℝ)) ^ 3 * (n : ℝ) ^ 2) = (n : ℝ) := by field_simp [hNp.ne']
  refine ⟨hM, ?_, ?_⟩
  · have he : Real.exp (-(n : ℝ) / 8) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · simpa only [hid, min_self, Nat.reduceAdd, Nat.cast_one, one_mul] using hbound

/-- A polynomial initialization budget is retained at a growing-np source rate. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
      3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    let delta := p * (1 - p) ^ n *
      (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
    ENNReal.ofReal (1 - ((n ^ 2 + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8)) * ENNReal.ofReal (M / delta) ≤
      (Fintype.card (Fin (n ^ 2 + 1) → BitString n) : ENNReal)⁻¹ *
        ∑ h : Fin (n ^ 2 + 1) → BitString n,
          runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
            {allZeros n} (h (historyMinimumCountIndex h)) := by
  filter_upwards [minOneMaxSource_uniformInitialization_eventual_runtimeLower
    1 (1 / 12) (by norm_num) (by norm_num), Filter.eventually_ge_atTop (1 : ℕ)] with n h hn
  have hNp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num, one_mul]
  exact h _ (Real.rpow_pos_of_pos hNp _) hp (n ^ 2)

/-- Actual query-index means at standard rate include every policy and target. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := 1 / (n : ℝ)
    let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
      3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    let delta := p * (1 - p) ^ n *
      (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
    ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 8)) * ENNReal.ofReal (M / delta) ≤
      ∫⁻ path : ℕ → BitString n,
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
        ∂uniformHistoryMutationTrajectoryMeasure π (by positivity : 0 ≤ p) hp1 0 := by
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_meanLower
    1 (1 / 6) (by norm_num) (by norm_num), Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNp : 0 < (n : ℝ) := by linarith
  have hp : 1 / (n : ℝ) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 6) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN (show (-1 : ℝ) ≤ -(2 / 3 : ℝ) - 1 / 6 by norm_num)
    simpa only [Real.rpow_neg_one, one_div, one_mul] using hh
  dsimp only
  intro hp1 π z
  simpa only [Nat.reduceAdd, Nat.cast_one, one_mul] using h (1 / (n : ℝ)) (by positivity) hp hp1 π z 0

/-- A polynomial initialization budget is kept in the genuine query-index law. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
      3 * Real.log (Real.log (n : ℝ)) - Real.log 8
    let delta := p * (1 - p) ^ n *
      (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) + Real.log (n : ℝ) / (n : ℝ) ^ 3)
    ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (1 - ((n ^ 2 + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8)) * ENNReal.ofReal (M / delta) ≤
      ∫⁻ path : ℕ → BitString n,
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
        ∂uniformHistoryMutationTrajectoryMeasure π (Real.rpow_nonneg (Nat.cast_nonneg n) _) hp1 (n ^ 2) := by
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_meanLower
    1 (1 / 12) (by norm_num) (by norm_num), Filter.eventually_ge_atTop (1 : ℕ)] with n h hn
  have hNp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num, one_mul]
  dsimp only
  intro hp1 π z
  exact h _ (Real.rpow_pos_of_pos hNp _) hp hp1 π z (n ^ 2)

/-- The reused decidability-invariance lemma connects actual survival levels. -/
example : let P := onePlusOneTransition (1 / 4) (fun z : BitString 1 => -(oneCount z : ℝ))
    finiteLevelSurvival P ({allZeros 1} : Set (BitString 1))ᶜ 3 (allOnes 1) =
      finiteLevelSurvival P {z | 0 < oneCount z} 3 (allOnes 1) := by
  apply finiteLevelSurvival_level_congr
  ext z
  change z ≠ allZeros 1 ↔ 0 < oneCount z
  exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point z))).symm


/-- The normalized source bound is positive at the standard rate for every policy and target. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := 1 / (n : ℝ)
    0 < (1 / 2 : ℝ) * Real.log (n : ℝ) / (p * (1 - p) ^ n) ∧
    ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (n : ℝ) / (p * (1 - p) ^ n)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π (by positivity : 0 ≤ p) hp1 0 := by
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    1 (1 / 6) 1 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hNp : 0 < (n : ℝ) := by linarith
  have hp : 1 / (n : ℝ) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 6) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN.le (show (-1 : ℝ) ≤ -(2 / 3 : ℝ) - 1 / 6 by norm_num)
    simpa only [Real.rpow_neg_one, one_div, one_mul] using hh
  have hpLt : 1 / (n : ℝ) < 1 := (div_lt_one hNp).mpr hN
  have hid : 1 / ((1 / (n : ℝ)) ^ 3 * (n : ℝ) ^ 2) = (n : ℝ) := by field_simp [hNp.ne']
  dsimp only
  refine ⟨div_pos (mul_pos (by norm_num) (Real.log_pos hN))
    (mul_pos (by positivity) (pow_pos (sub_pos.mpr hpLt) n)), ?_⟩
  intro hp1 π z
  simpa only [hid, min_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    h (1 / (n : ℝ)) (by positivity) hp hp1 π z 0 (by norm_num)

/-- The normalized result retains growing np and a quadratic initialization budget. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal ((3 / 4 : ℝ) *
        min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) / (p * (1 - p) ^ n)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure π (Real.rpow_nonneg (Nat.cast_nonneg n) _) hp1 (n ^ 2) := by
  filter_upwards [minOneMaxSource_initializedQueryIndex_eventual_normalizedLower
    1 (1 / 12) 2 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (1 : ℕ)] with n h hn
  have hNp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num, one_mul]
  dsimp only
  intro hp1 π z
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
    h _ (Real.rpow_pos_of_pos hNp _) hp hp1 π z (n ^ 2) hm


/-- A positive fixed-scale bound below c1 retains every policy and target. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (1 / 2) / (n : ℝ)
    let b : ℝ := (1 - (1 / 4 : ℝ)) * (Real.exp (1 / 2) / (1 / 2)) * (n : ℝ) * Real.log (n : ℝ)
    0 < ENNReal.ofReal b ∧ ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal b ≤ ∫⁻ path : ℕ → BitString n,
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
        ∂uniformHistoryMutationTrajectoryMeasure π (by positivity : 0 ≤ p) hp1 0 := by
  filter_upwards [mutationBased_fixedScale_eventual_queryMeanLower
    (1 / 2) 1 (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hNp : 0 < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  dsimp only
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro hp1 π z
  exact h hp1 π z 0 (by norm_num)

/-- The c2 branch retains its nonzero constant log loss and quadratic initialization. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := 2 / (n : ℝ)
    let b : ℝ := (1 - (1 / 4 : ℝ)) * (Real.exp 2 / 2) * (n : ℝ) * Real.log (n : ℝ)
    0 < ENNReal.ofReal b ∧ ∀ (hp1 : p ≤ 1) (π : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal b ≤ ∫⁻ path : ℕ → BitString n,
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
        ∂uniformHistoryMutationTrajectoryMeasure π (by positivity : 0 ≤ p) hp1 (n ^ 2) := by
  filter_upwards [mutationBased_fixedScale_eventual_queryMeanLower
    2 2 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (3 : ℕ)] with n h hn
  have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hNp : 0 < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  dsimp only
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro hp1 π z
  exact h hp1 π z (n ^ 2) hm


private noncomputable def p10ExceptionalSubstandardRate (n : ℕ) : ℝ :=
  if n = 0 then -1 else 1 / (n : ℝ) ^ 2

/-- Finite inadmissible exceptions do not impose a global rate hypothesis. -/
example (A : ℝ) (hA : 0 < A) : ∀ᶠ n : ℕ in Filter.atTop,
    (0 ≤ p10ExceptionalSubstandardRate n ∧ p10ExceptionalSubstandardRate n ≤ 1) ∧
    0 < ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ∧
    ∀ (hp0 : 0 ≤ p10ExceptionalSubstandardRate n) (hp1 : p10ExceptionalSubstandardRate n ≤ 1)
      (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure pi hp0 hp1 0 := by
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < p10ExceptionalSubstandardRate n := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    simp only [p10ExceptionalSubstandardRate, if_neg (by omega : n ≠ 0)]
    positivity
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p10ExceptionalSubstandardRate n)
      Filter.atTop (nhds (0 : ℝ)) := by
    have hi : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
    apply hi.congr'
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [p10ExceptionalSubstandardRate, if_neg (by omega : n ≠ 0)]
    field_simp [hN]
  filter_upwards [mutationBased_substandard_eventual_queryMeanLower p10ExceptionalSubstandardRate hpos hlim
    A 1 0 hA (by norm_num), Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hN : 0 < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN1
  have hrate : p10ExceptionalSubstandardRate n = 1 / (n : ℝ) ^ 2 := by
    simp only [p10ExceptionalSubstandardRate, if_neg (by omega : n ≠ 0)]
  have hrate0 : 0 ≤ p10ExceptionalSubstandardRate n := by rw [hrate]; positivity
  have hrate1 : p10ExceptionalSubstandardRate n ≤ 1 := by
    rw [hrate]
    apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).2
    nlinarith
  refine ⟨⟨hrate0, hrate1⟩, ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro hp0 hp1 pi z
  exact h hp0 hp1 pi z 0 (by norm_num)

/-- Exponentially tiny rates retain the actual mean and polynomial initialization budget. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (100 * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure pi (Real.exp_pos (-(n : ℝ))).le
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) (n ^ 2) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
    simpa only [Function.comp_def, Real.rpow_one, neg_one_mul] using hh
  filter_upwards [mutationBased_substandard_eventual_queryMeanLower (fun n => Real.exp (-(n : ℝ)))
    (Filter.Eventually.of_forall (fun n => Real.exp_pos (-(n : ℝ)))) hlim
    100 2 2 (by norm_num) (by norm_num), Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  intro pi z
  exact h (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) pi z (n ^ 2) hm

/-- A growing-np family inside a nontrivial C2 envelope exceeds arbitrary fixed multiples. -/
example (A : ℝ) (hA : 0 < A) : ∀ᶠ n : ℕ in Filter.atTop,
    let p : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    ∀ (hp1 : p ≤ 1) (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (A * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure pi (Real.rpow_nonneg (Nat.cast_nonneg n) _) hp1 (n ^ 2) := by
  let p : ℕ → ℝ := fun n => (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hnp : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p n) Filter.atTop Filter.atTop := by
    have hh : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    change (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))
    calc
      _ = (n : ℝ) ^ ((1 : ℝ) + -(3 / 4)) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_add hN _ _
      _ = _ := by rw [Real.rpow_one]
  have hsrc : ∀ᶠ n : ℕ in Filter.atTop, p n ≤ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ) - 1 / 12) := by
    filter_upwards [] with n
    dsimp only [p]
    rw [show -(2 / 3 : ℝ) - 1 / 12 = -(3 / 4) by norm_num]
    have hh := Real.rpow_nonneg (Nat.cast_nonneg n) (-(3 / 4 : ℝ))
    nlinarith only [hh]
  filter_upwards [mutationBased_superstandard_smallRate_eventual_queryMeanLower p 2 (1 / 12)
    (by norm_num) (by norm_num) hnp hsrc A 2 2 hA (by norm_num),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hn
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  dsimp only
  intro hp1 pi z
  exact h (Real.rpow_nonneg (Nat.cast_nonneg n) _) hp1 pi z (n ^ 2) hm


/-- A nonconstant Boolean observable has the expected actual two-sample marginal. -/
example : (∑ h : Fin 2 → Bool, if h 0 then (1 : ℝ) else 0) / 4 = 1 / 2 := by
  have h := uniformTuple_coordinate_mean (ι := Fin 2) (0 : Fin 2)
    (fun b : Bool => if b then (1 : ℝ) else 0)
  norm_num at h ⊢
  exact h

/-- The half-rate point-query bound is positive and uniform over actual histories. -/
example (pi : MutationHistoryParentPolicy 2) (h : Fin 3 → BitString 2) (z : BitString 2) :
    historyMutationOffspringWeight pi (1 / 2) h z ≤ 1 / 4 := by
  have hbound := historyMutationOffspringWeight_target_le pi
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) h z
  norm_num at hbound
  exact hbound

/-- One genuine future mutation after initialization has avoidance mass at least one half. -/
example (pi : MutationHistoryParentPolicy 2) (z : BitString 2) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) 0 (historyMutationTargetAvoidanceEvent z 1) := by
  have h := mutationBased_uniformInitialization_finite_avoidance_lower pi z
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) 0 1
  norm_num at h ⊢
  exact h

/-- The initialization-time bound includes the actual initial hit probability. -/
example (pi : MutationHistoryParentPolicy 2) (z : BitString 2) :
    ENNReal.ofReal (3 / 4 : ℝ) ≤
      uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1) 0 (historyMutationTargetAvoidanceEvent z 0) := by
  have h := mutationBased_uniformInitialization_finite_avoidance_lower pi z
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) 0 0
  norm_num at h ⊢
  exact h

/-- Two iid initial samples retain repetitions and a positive further-query tail. -/
example (pi : MutationHistoryParentPolicy 2) (z : BitString 2) :
    ENNReal.ofReal (1 / 4 : ℝ) ≤
      uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 (historyMutationTargetAvoidanceEvent z 2) := by
  have h := mutationBased_uniformInitialization_finite_avoidance_lower pi z
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 1
  norm_num at h ⊢
  exact h


/-- The large-rate branch gives a positive actual cubic mean for quadratic initialization. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    0 < ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ∧
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
            ∂uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (n ^ 2) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [mutationBased_largeRate_eventual_queryMeanLower 2 2,
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hc hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro pi z
  exact h (1 / 2) (by norm_num) (by norm_num) (by norm_num) hc.le pi z (n ^ 2) hm

private noncomputable def p10AlternatingSuperRate (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) ^ (-(7 / 8 : ℝ)) else (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- A genuinely alternating small/large family retains valid rates, positive lower
bounds, all actual policies/targets and quadratic initialization. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    0 < ENNReal.ofReal (100 * (n : ℝ) * Real.log (n : ℝ)) ∧
    ∃ hpHalf : p10AlternatingSuperRate n ≤ 1 / 2,
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (100 * (n : ℝ) * Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
            ∂uniformHistoryMutationTrajectoryMeasure pi
              (by dsimp only [p10AlternatingSuperRate]; split_ifs <;> positivity : 0 ≤ p10AlternatingSuperRate n)
              (hpHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (n ^ 2) := by
  have hroot : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hnp : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p10AlternatingSuperRate n) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hroot.eventually (Filter.eventually_ge_atTop b),
      Filter.eventually_ge_atTop (1 : ℕ)] with n hb hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlo : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ p10AlternatingSuperRate n := by
      dsimp only [p10AlternatingSuperRate]
      split_ifs
      · exact le_rfl
      · exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hprod : (n : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) = (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN]; norm_num
    calc
      b ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hb
      _ = (n : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) := hprod.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg n)
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [mutationBased_superstandard_eventual_queryMeanLower p10AlternatingSuperRate hnp
      100 2 2 (by norm_num) (by norm_num),
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop (2 : ℕ)] with n h hc hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hupper : p10AlternatingSuperRate n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [p10AlternatingSuperRate]
    split_ifs
    · exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    · exact le_rfl
  have hhalf : p10AlternatingSuperRate n ≤ 1 / 2 := (hupper.trans_lt hc).le
  have hp0 : 0 ≤ p10AlternatingSuperRate n := by
    dsimp only [p10AlternatingSuperRate]; split_ifs <;> positivity
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), hhalf, ?_⟩
  intro pi z
  exact h hp0 hhalf (hhalf.trans (by norm_num)) pi z (n ^ 2) hm


/-- The full probability theorem is nonvacuous at a constant valid rate, with
quadratically many iid initial queries and a genuinely exponential threshold. -/
example : ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ n : ℕ in Filter.atTop,
    1 < (2 : ℝ) ^ (alpha * (n : ℝ) ^ (1 : ℝ)) ∧
    0 < ENNReal.ofReal (1 - (2 : ℝ) ^ (-(alpha * (n : ℝ) ^ (1 : ℝ)))) ∧
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-(alpha * (n : ℝ) ^ (1 : ℝ)))) ≤
        uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) (n ^ 2)
          (runtimeTailEvent (fun path : ℕ → BitString n =>
            transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path)
            (ENNReal.ofReal ((2 : ℝ) ^ (alpha * (n : ℝ) ^ (1 : ℝ))))) := by
  obtain ⟨alpha, ha, h⟩ := mutationBased_largeRate_eventual_queryTailLower
    (1 / 4) 1 2 2 (by norm_num) (by norm_num)
  refine ⟨alpha, ha, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hex : 0 < alpha * (n : ℝ) ^ (1 : ℝ) := by positivity
  have herr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hex)
  refine ⟨Real.one_lt_rpow (by norm_num) hex, ENNReal.ofReal_pos.mpr (sub_pos.mpr herr), ?_⟩
  intro pi z
  apply hn (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) pi z (n ^ 2)
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  nlinarith

/-- A sublinear exponent and a genuinely vanishing rate still give the source
stretched-exponential tail, uniformly over all actual parent policies and targets. -/
example : ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ n : ℕ in Filter.atTop,
    1 < (2 : ℝ) ^ (alpha * (n : ℝ) ^ (1 / 2 : ℝ)) ∧
    ∃ hpHalf : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2,
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-(alpha * (n : ℝ) ^ (1 / 2 : ℝ)))) ≤
        uniformHistoryMutationTrajectoryMeasure pi (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)))
          (hpHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (n ^ 2)
          (runtimeTailEvent (fun path : ℕ → BitString n =>
            transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path)
            (ENNReal.ofReal ((2 : ℝ) ^ (alpha * (n : ℝ) ^ (1 / 2 : ℝ))))) := by
  obtain ⟨alpha, ha, h⟩ := mutationBased_largeRate_eventual_queryTailLower
    1 (1 / 2) 2 2 (by norm_num) (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine ⟨alpha, ha, ?_⟩
  filter_upwards [h, hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hh hn1
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  refine ⟨Real.one_lt_rpow (by norm_num) (by positivity), hh.le, ?_⟩
  intro pi z
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  exact hn _ (by positivity) hh.le (hh.le.trans (by norm_num)) (by norm_num) pi z (n ^ 2) hm


/-- A genuine high-rate mutation retains positive arbitrary-target avoidance. -/
example (pi : MutationHistoryParentPolicy 2) (z : BitString 2) :
    ENNReal.ofReal (3 / 16 : ℝ) ≤
      uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) ≤ 1) 0 (historyMutationTargetAvoidanceEvent z 1) := by
  have h := historyMutation_uniformInitialization_finite_avoidance_lower pi z
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) 0 1
  norm_num at h ⊢
  exact h

/-- The moderate high-rate family has a growing exponential threshold and
positive actual mean for every history policy with quadratic initialization. -/
example : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
    1 < Real.exp (a * (n : ℝ)) ∧
    0 < ENNReal.ofReal (Real.exp (a * (n : ℝ)) / 2) ∧
    ∀ (pi : MutationHistoryParentPolicy n) (z : BitString n),
      ENNReal.ofReal (Real.exp (a * (n : ℝ)) / 2) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
            ∂uniformHistoryMutationTrajectoryMeasure pi (by norm_num : (0 : ℝ) ≤ 2 / 3)
              (by norm_num : (2 / 3 : ℝ) ≤ 1) (n ^ 2) := by
  obtain ⟨a, ha, h⟩ := historyMutation_moderateRate_eventual_queryMeanLower 2 2
  refine ⟨a, ha, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  refine ⟨Real.one_lt_exp_iff.mpr (by positivity), ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro pi z
  exact hn (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) pi z (n ^ 2) hm

/-- The literal selected-algorithm bound is positive, with arbitrary fitness
and target; it does not assume a history-policy embedding. -/
example (fitness : BitString 2 → ℝ) (z : BitString 2) :
    ENNReal.ofReal (4 / 3 : ℝ) ≤ (4 : ENNReal)⁻¹ *
      ∑ x : BitString 2, runtimeSup (onePlusOneTransition (3 / 4) fitness) ({z} : Set (BitString 2)) x := by
  have h := onePlusOne_moderateRate_uniformRuntimeMean_lower
    (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 3 / 4) fitness z
  norm_num at h ⊢
  exact h


/-- Unequal positive sorted weights exercise the genuine cardinality invariant. -/
example : let w : Fin 3 → ℝ := fun i => 3 - (i.val : ℝ)
    let x : BitString 3 := fun i => decide (i.val < 2)
    (∑ i : Fin 3, if i.val < 2 then w i else 0) ≤ linearFitness w x ∧ 2 ≤ oneCount x := by
  let w : Fin 3 → ℝ := fun i => 3 - (i.val : ℝ)
  let x : BitString 3 := fun i => decide (i.val < 2)
  have hw : PositiveLinearWeights w := by
    intro i
    have hi : (i.val : ℝ) < 3 := by exact_mod_cast i.isLt
    dsimp only [w]
    linarith
  have hm : NonincreasingLinearWeights w := by
    intro i j hij
    have h : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    dsimp only [w]
    linarith
  have hx : (∑ i : Fin 3, if i.val < 2 then w i else 0) ≤ linearFitness w x := by
    norm_num [linearFitness, w, x, bitValueReal, Fin.sum_univ_succ]
  exact ⟨hx, linearFitness_topPrefix_le_imp_oneCount w hw hm 2 (by norm_num) x hx⟩

/-- Odd dimension uses the genuine nonoptimal ceil-half cylinder at a near-one rate. -/
example (w : Fin 3 → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w) :
    ENNReal.ofReal (8 : ℝ) ≤ (8 : ENNReal)⁻¹ * ∑ x : BitString 3,
      runtimeSup (onePlusOneTransition (7 / 8) (linearFitness w)) ({allOnes 3} : Set (BitString 3)) x := by
  have h := onePlusOne_uniformPrefix_runtimeMean_lower
    (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1) w hw hm 2 (by norm_num)
  norm_num at h ⊢
  exact h

/-- The combined high-rate endpoint includes the moderate branch on actual weights. -/
example (w : Fin 3 → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w) :
    ENNReal.ofReal (32 / 27 : ℝ) ≤ (8 : ENNReal)⁻¹ * ∑ x : BitString 3,
      runtimeSup (onePlusOneTransition (2 / 3) (linearFitness w)) ({allOnes 3} : Set (BitString 3)) x := by
  have h := onePlusOne_highRate_uniformRuntimeMean_lower (by norm_num : 2 ≤ 3)
    (by norm_num : (1 / 2 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) w hw hm
  norm_num at h ⊢
  exact h

/-- The same uniform exponential lower bound covers the near-one branch. -/
example (w : Fin 3 → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w) :
    ENNReal.ofReal (32 / 27 : ℝ) ≤ (8 : ENNReal)⁻¹ * ∑ x : BitString 3,
      runtimeSup (onePlusOneTransition (7 / 8) (linearFitness w)) ({allOnes 3} : Set (BitString 3)) x := by
  have h := onePlusOne_highRate_uniformRuntimeMean_lower (by norm_num : 2 ≤ 3)
    (by norm_num : (1 / 2 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1) w hw hm
  norm_num at h ⊢
  exact h


/-- A positive full-mask event swaps equal-fitness points; XOR preserves tie acceptance. -/
example : let x : BitString 2 := ![true, false]
    let y : BitString 2 := ![false, true]
    0 < mutationMaskWeight (7 / 8) (Finset.univ : MutationMask 2) ∧
    selectedAfterMask oneMaxReal x Finset.univ = y ∧
    onePlusOneTransition (7 / 8) (fun z => oneMaxReal (bitStringXor (allOnes 2) z))
      (bitStringXor (allOnes 2) x) (bitStringXor (allOnes 2) y) =
      onePlusOneTransition (7 / 8) oneMaxReal x y := by
  refine ⟨by norm_num [mutationMaskWeight], ?_, onePlusOneTransition_xor _ _ _ _ _⟩
  have hx : oneMaxReal (![true, false] : BitString 2) = 1 := by
    change (oneCount (![true, false] : BitString 2) : ℝ) = 1
    exact_mod_cast (show oneCount (![true, false] : BitString 2) = 1 by decide)
  have hy : oneMaxReal (![false, true] : BitString 2) = 1 := by
    change (oneCount (![false, true] : BitString 2) : ℝ) = 1
    exact_mod_cast (show oneCount (![false, true] : BitString 2) = 1 by decide)
  have hmut : mutateWithMask (![true, false] : BitString 2) Finset.univ = ![false, true] := by
    funext i; fin_cases i <;> simp [mutateWithMask, flipBit]
  simp [selectedAfterMask, hmut, elitistSelect, hx, hy]

/-- Pointwise runtime transport retains a positive waiting-time lower bound at high p. -/
example : (1 : ENNReal) ≤
    runtimeSup (onePlusOneTransition (7 / 8) (fun z : BitString 2 => oneMaxReal (bitStringXor (allOnes 2) z)))
      ({allZeros 2} : Set (BitString 2)) (allOnes 2) := by
  have ht : bitStringXor (allOnes 2) (allOnes 2) = allZeros 2 := by funext i; rfl
  have hx : bitStringXor (allOnes 2) (allZeros 2) = allOnes 2 := by funext i; rfl
  have h := onePlusOne_runtimeSup_xor (allOnes 2) oneMaxReal (7 / 8) (allOnes 2) (allZeros 2)
  rw [ht, hx] at h
  rw [h]
  have hb := finiteHorizonRuntime_ofReal_le_runtimeSup (onePlusOneTransition (7 / 8) oneMaxReal)
    ({allOnes 2} : Set (BitString 2)) 1 (allZeros 2)
  have hne : (allZeros 2 : BitString 2) ≠ allOnes 2 := by
    intro he; have hi := congrFun he (0 : Fin 2); simp [allZeros, allOnes] at hi
  simpa [finiteHorizonRuntime, hne, expectedValueAfter] using hb

/-- A genuine negative coefficient and high rate use the actual signed target. -/
example : ENNReal.ofReal (8 / 9 : ℝ) ≤ (4 : ENNReal)⁻¹ *
    (∑ x : BitString 2,
      runtimeSup (onePlusOneTransition (7 / 8) (linearFitness (![-2, 1] : Fin 2 → ℝ)))
        ({![false, true]} : Set (BitString 2)) x) := by
  let w : Fin 2 → ℝ := ![-2, 1]
  have hw : PositiveLinearWeights (fun i => |w i|) := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights (fun i => |w i|) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have ht : bitStringXor (fun i => decide (w i < 0)) (allOnes 2) = (![false, true] : BitString 2) := by
    funext i; fin_cases i <;> norm_num [w, bitStringXor, allOnes]
  have hb := onePlusOne_highRate_uniformRuntimeMean_lower (by norm_num : 2 ≤ 2)
    (by norm_num : (1 / 2 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1) (fun i => |w i|) hw hm
  have hnrm := onePlusOne_uniformLinearRuntimeMean_abs w (7 / 8)
  dsimp only at hnrm
  rw [ht] at hnrm
  rw [← hnrm] at hb
  norm_num at hb ⊢
  exact hb


/-- Signed, unsorted coefficients and a nonzero offset use the intrinsic optimizer set. -/
example : ENNReal.ofReal (8 / 9 : ℝ) ≤ (4 : ENNReal)⁻¹ * ∑ x : BitString 2,
    runtimeSup (onePlusOneTransition (7 / 8)
      (fun y => linearFitness (![1, -2] : Fin 2 → ℝ) y + 5))
      (finiteGlobalMaximizers (fun y => linearFitness (![1, -2] : Fin 2 → ℝ) y + 5)) x := by
  have h := onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower
    (by norm_num : 2 ≤ 2) (by norm_num : (1 / 2 : ℝ) < 7 / 8)
    (by norm_num : (7 / 8 : ℝ) < 1) (![1, -2] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> norm_num) 5
  norm_num at h ⊢
  exact h


/-- An odd-dimensional three-cycle sorting case combines signs, order and offset. -/
example : ENNReal.ofReal (32 / 27 : ℝ) ≤ (8 : ENNReal)⁻¹ * ∑ x : BitString 3,
    runtimeSup (onePlusOneTransition (7 / 8)
      (fun y => linearFitness (![1, -3, 2] : Fin 3 → ℝ) y + 5))
      (finiteGlobalMaximizers (fun y => linearFitness (![1, -3, 2] : Fin 3 → ℝ) y + 5)) x := by
  have h := onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower
    (by norm_num : 2 ≤ 3) (by norm_num : (1 / 2 : ℝ) < 7 / 8)
    (by norm_num : (7 / 8 : ℝ) < 1) (![1, -3, 2] : Fin 3 → ℝ)
    (by intro i; fin_cases i <;> norm_num) 5
  norm_num at h ⊢
  exact h


example : wittAdaptivePotentialWeight (1/2) 2 (![2,1] : Fin 2 → ℝ) 0 = 2 ∧
    wittAdaptivePotentialWeight (1/2) 2 (![2,1] : Fin 2 → ℝ) 1 = 1 := by
  norm_num [wittAdaptivePotentialWeight, Finset.univ_fin2, Finset.inf'_insert, Finset.inf'_singleton, Finset.filter_insert, Finset.filter_singleton, Fin.le_def, Matrix.cons_val_two]

example : wittAdaptivePotentialWeight (1/2) 2 (![4,1] : Fin 2 → ℝ) 0 = 3 := by
  norm_num [wittAdaptivePotentialWeight, Finset.univ_fin2, Finset.inf'_insert, Finset.inf'_singleton, Finset.filter_insert, Finset.filter_singleton, Fin.le_def, Matrix.cons_val_two]

example : wittAdaptivePotentialWeight (1/2) 2 (![1,1] : Fin 2 → ℝ) 0 = 1 := by
  norm_num [wittAdaptivePotentialWeight, Finset.univ_fin2, Finset.inf'_insert, Finset.inf'_singleton, Finset.filter_insert, Finset.filter_singleton, Fin.le_def, Matrix.cons_val_two]

example :
    let w : Fin 3 → ℝ := ![12,10,1]
    let g := wittAdaptivePotentialWeight (1/2) 2 w
    g 0 = 6 ∧ g 1 = 5 ∧ g 2 = 1 ∧ g 0 / w 0 = 5 / w 1 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  norm_num [wittAdaptivePotentialWeight, hu, Finset.inf'_insert, Finset.inf'_singleton, Finset.filter_insert, Finset.filter_singleton, Fin.le_def, Matrix.cons_val_two]

example :
    let w : Fin 3 → ℝ := ![12,10,1]
    let g := wittAdaptivePotentialWeight (1/2) 2 w
    ∃ k : Fin 3, 0 ≤ k ∧ g k = (5 : ℝ) ^ (2-k.val) ∧
      g 0 / w 0 = (5 : ℝ) ^ (2-k.val) / w k ∧ ∀ j, j ≤ k → g j / w j ≤ g 0 / w 0 := by
  let w : Fin 3 → ℝ := ![12,10,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hs : NonincreasingLinearWeights w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have h := (wittAdaptivePotentialWeight_geometry (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<2) w hw hs).2.2.2 (0 : Fin 3)
  norm_num only at h
  exact h

example : wittAdaptivePotentialWeight (1/2) 2 (![7] : Fin 1 → ℝ) 0 = 1 := by
  norm_num [wittAdaptivePotentialWeight, Finset.univ_unique, Finset.inf'_singleton]


example :
    let w : Fin 2 → ℝ := ![4,1]
    let g := wittAdaptivePotentialWeight (7/8) 2 w
    (7/128 : ℝ) * linearErrorPotential g (allZeros 2) ≤
      driftAt (onePlusOneTransition (7/8) (linearFitness w)) (linearErrorPotential g) (allZeros 2) := by
  let w : Fin 2 → ℝ := ![4,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have h := wittAdaptivePotential_drift_lower (by decide : 2≤2)
    (by norm_num : (0:ℝ)<7/8) (by norm_num : (7/8:ℝ)<1)
    (by norm_num : (1:ℝ)<2) w hw hm (allZeros 2)
  norm_num at h
  exact h

example :
    let w : Fin 2 → ℝ := ![1,1]
    let g := wittAdaptivePotentialWeight (1/2) 2 w
    (1/8 : ℝ) * linearErrorPotential g (allZeros 2) ≤
      driftAt (onePlusOneTransition (1/2) (linearFitness w)) (linearErrorPotential g) (allZeros 2) := by
  let w : Fin 2 → ℝ := ![1,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have h := wittAdaptivePotential_drift_lower (by decide : 2≤2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (by norm_num : (1:ℝ)<2) w hw hm (allZeros 2)
  norm_num at h
  exact h

example :
    let w : Fin 4 → ℝ := ![100,99,1,1]
    let x : BitString 4 := ![false,true,true,true]
    let M : MutationMask 4 := {0,1,2}
    let g := wittAdaptivePotentialWeight (1/2) 2 w
    (linearErrorPotential g x -
      linearErrorPotential g (selectedAfterMask (linearFitness w) x M) = (-2/11 : ℝ)) ∧
    mutationMaskWeight (1/2) M = (1/16 : ℝ) ∧
    (225/88 : ℝ) ≤ driftAt (onePlusOneTransition (1/2) (linearFitness w)) (linearErrorPotential g) x := by
  let w : Fin 4 → ℝ := ![100,99,1,1]
  let x : BitString 4 := ![false,true,true,true]
  let M : MutationMask 4 := {0,1,2}
  let g := wittAdaptivePotentialWeight (1/2) 2 w
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have hgeom := wittAdaptivePotentialWeight_geometry
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (by norm_num : (1:ℝ)<2) w hw hm
  have hg3 : g 3 = 1 := by
    have hb := hgeom.1 (3 : Fin 4)
    change 1 ≤ g 3 ∧ g 3 ≤ 1 at hb
    exact le_antisymm hb.2 hb.1
  have hrec (i j : Fin 4) (hij : j.val = i.val+1) :
      g i = min ((1 + 2*(1/2:ℝ)/(1-1/2)^(4-1))^(4-1-i.val)) (g j*w i/w j) :=
    hgeom.2.2.1 i j hij
  have hg2 : g 2 = 1 := by
    have hr := hrec 2 3 (by decide)
    norm_num [w,hg3,Matrix.cons_val_two,Matrix.cons_val_three] at hr
    exact hr
  have hg1 : g 1 = 81 := by
    have hr := hrec 1 2 (by decide)
    norm_num [w,hg2,Matrix.cons_val_two,Matrix.cons_val_three] at hr
    exact hr
  have hg0 : g 0 = 900/11 := by
    have hr := hrec 0 1 (by decide)
    norm_num [w,hg1] at hr
    exact hr
  have hmut : mutateWithMask x M = (![true,false,false,true] : BitString 4) := by
    funext j
    fin_cases j <;> decide
  have hacc : Accepts (linearFitness w) x (mutateWithMask x M) := by
    rw [hmut]
    norm_num [Accepts,linearFitness,w,x,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]
  have hsel : selectedAfterMask (linearFitness w) x M = (![true,false,false,true] : BitString 4) := by
    unfold selectedAfterMask
    rw [elitistSelect_of_accepts (linearFitness w) x (mutateWithMask x M) hacc, hmut]
  have hneg : linearErrorPotential g x -
      linearErrorPotential g (selectedAfterMask (linearFitness w) x M) = (-2/11:ℝ) := by
    rw [hsel]
    norm_num [linearErrorPotential,x,Fin.sum_univ_four,hg0,hg1,hg2,hg3,Matrix.cons_val_two,Matrix.cons_val_three]
  have hmass : mutationMaskWeight (1/2) M = (1/16:ℝ) := by
    have hcard : M.card = 3 := by decide
    norm_num [mutationMaskWeight,hcard]
  have hV : linearErrorPotential g x = 900/11 := by
    norm_num [linearErrorPotential,x,Fin.sum_univ_four,hg0,hg1,hg2,hg3,Matrix.cons_val_two,Matrix.cons_val_three]
  have hl := wittAdaptivePotential_drift_lower (by decide : 2≤4)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (by norm_num : (1:ℝ)<2) w hw hm x
  change (1/2:ℝ)*(1-1/2)^(4-1)*(1-1/2)*linearErrorPotential g x ≤ _ at hl
  rw [hV] at hl
  norm_num at hl
  exact ⟨hneg,hmass,hl⟩


example :
    let w : Fin 1 → ℝ := ![7]
    let x : BitString 1 := allZeros 1
    let V := linearErrorPotential (wittAdaptivePotentialWeight (1/2 : ℝ) (2 : ℝ) w) x
    let s : ℝ := (1 - (1/2 : ℝ)) ^ (1 - 1)
    1 ≤ V ∧ Real.log V ≤ (1 : ℝ) * (2 : ℝ) * (1/2 : ℝ) / s + Real.log (s / (1/2 : ℝ)) - Real.log (2 : ℝ) := by
  let w : Fin 1 → ℝ := ![7]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i; norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i; fin_cases j; norm_num [w] at *
  simpa only [Nat.cast_one] using wittAdaptivePotential_initial_bounds (by decide : 0 < 1)
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1) (by norm_num : 1 < (2 : ℝ))
    w hw hm (allZeros 1) (by decide)

example :
    let w : Fin 2 → ℝ := ![4,1]
    let x : BitString 2 := (![false,true] : BitString 2)
    let V := linearErrorPotential (wittAdaptivePotentialWeight (7/8 : ℝ) (2 : ℝ) w) x
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    1 ≤ V ∧ Real.log V ≤ (2 : ℝ) * (2 : ℝ) * (7/8 : ℝ) / s + Real.log (s / (7/8 : ℝ)) - Real.log (2 : ℝ) := by
  let w : Fin 2 → ℝ := ![4,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  exact wittAdaptivePotential_initial_bounds (by decide : 0 < 2)
    (by norm_num : 0 < (7/8 : ℝ)) (by norm_num : (7/8 : ℝ) < 1) (by norm_num : 1 < (2 : ℝ))
    w hw hm (![false,true] : BitString 2) (by decide)

example :
    let w : Fin 3 → ℝ := ![12,10,1]
    let x : BitString 3 := allZeros 3
    let V := linearErrorPotential (wittAdaptivePotentialWeight (1/2 : ℝ) (3/2 : ℝ) w) x
    let s : ℝ := (1 - (1/2 : ℝ)) ^ (3 - 1)
    1 ≤ V ∧ Real.log V ≤ (3 : ℝ) * (3/2 : ℝ) * (1/2 : ℝ) / s + Real.log (s / (1/2 : ℝ)) - Real.log (3/2 : ℝ) := by
  let w : Fin 3 → ℝ := ![12,10,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  exact wittAdaptivePotential_initial_bounds (by decide : 0 < 3)
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1) (by norm_num : 1 < (3/2 : ℝ))
    w hw hm (allZeros 3) (by decide)

example :
    let w : Fin 1 → ℝ := ![7]
    let s : ℝ := (1 - (1/2 : ℝ)) ^ (1 - 1)
    let b : ℝ := s⁻¹ * ((1 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (1/2 : ℝ)) + ((1 - 1 : ℕ) : ℝ) * Real.log (1 - (1/2 : ℝ)) + 1) /
        (((2 : ℝ) - 1) * (1/2 : ℝ)))
    runtimeSup (onePlusOneTransition (1/2 : ℝ) (linearFitness w)) (oneMaxTarget 1) (allZeros 1) ≤ ENNReal.ofReal b := by
  let w : Fin 1 → ℝ := ![7]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i ; norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i ; fin_cases j ; norm_num [w] at *
  simpa only [Nat.cast_one, Nat.cast_ofNat] using wittAdaptive_runtimeSup_le_source_b1 (by decide : 0 < 1)
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1) (by norm_num : 1 < (2 : ℝ))
    w hw hm (allZeros 1)

example :
    let w : Fin 2 → ℝ := ![4,1]
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    let b : ℝ := s⁻¹ * ((2 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (7/8 : ℝ)) + ((2 - 1 : ℕ) : ℝ) * Real.log (1 - (7/8 : ℝ)) + 1) /
        (((2 : ℝ) - 1) * (7/8 : ℝ)))
    runtimeSup (onePlusOneTransition (7/8 : ℝ) (linearFitness w)) (oneMaxTarget 2) (allZeros 2) ≤ ENNReal.ofReal b := by
  let w : Fin 2 → ℝ := ![4,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  simpa only [Nat.cast_one, Nat.cast_ofNat] using wittAdaptive_runtimeSup_le_source_b1 (by decide : 0 < 2)
    (by norm_num : 0 < (7/8 : ℝ)) (by norm_num : (7/8 : ℝ) < 1) (by norm_num : 1 < (2 : ℝ))
    w hw hm (allZeros 2)

example :
    let w : Fin 2 → ℝ := ![4,1]
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    let b : ℝ := s⁻¹ * ((2 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (7/8 : ℝ)) + ((2 - 1 : ℕ) : ℝ) * Real.log (1 - (7/8 : ℝ)) + (1 : ℝ)) /
        (((2 : ℝ) - 1) * (7/8 : ℝ)))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (7/8 : ℝ) (linearFitness w))
        (onePlusOneTransition_stochastic (by norm_num : (0 : ℝ) ≤ 7/8) (by norm_num : (7/8 : ℝ) ≤ 1) (linearFitness w)) (allZeros 2))
      (transitionTrajectoryFirstHittingTime (oneMaxTarget 2) (allZeros 2)) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-(1 : ℝ))) := by
  let w : Fin 2 → ℝ := ![4,1]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i <;> norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  simpa only [Nat.cast_one, Nat.cast_ofNat] using wittAdaptive_firstHittingTime_tailMass_le_source_br
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 7/8) (by norm_num : (7/8 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw hm (allZeros 2) 1 (by norm_num)

example :
    let w : Fin 1 → ℝ := ![7]
    let s : ℝ := (1 - (1/2 : ℝ)) ^ (1 - 1)
    let b : ℝ := s⁻¹ * ((1 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (1/2 : ℝ)) + ((1 - 1 : ℕ) : ℝ) * Real.log (1 - (1/2 : ℝ)) + (2 : ℝ)) /
        (((2 : ℝ) - 1) * (1/2 : ℝ)))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (1/2 : ℝ) (linearFitness w))
        (onePlusOneTransition_stochastic (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) (linearFitness w)) (allOnes 1))
      (transitionTrajectoryFirstHittingTime (oneMaxTarget 1) (allOnes 1)) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-(2 : ℝ))) := by
  let w : Fin 1 → ℝ := ![7]
  have hw : PositiveLinearWeights w := by intro i; fin_cases i ; norm_num [w]
  have hm : NonincreasingLinearWeights w := by
    intro i j hij; fin_cases i ; fin_cases j ; norm_num [w] at *
  simpa only [Nat.cast_one, Nat.cast_ofNat] using wittAdaptive_firstHittingTime_tailMass_le_source_br
    (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw hm (allOnes 1) 2 (by norm_num)

open scoped Classical

example : (    ∃ (e : BitString 2 ≃ BitString 2) (a : Fin 2 → ℝ),
      PositiveLinearWeights a ∧ NonincreasingLinearWeights a ∧
      (∀ (p : ℝ) (x y : BitString 2),
        onePlusOneTransition p (linearFitness a) (e x) (e y) =
          onePlusOneTransition p (fun z => linearFitness (![1,-3] : Fin 2 → ℝ) z + (7 : ℝ)) x y) ∧
      (∀ x, x ∈ finiteGlobalMaximizers (fun z => linearFitness (![1,-3] : Fin 2 → ℝ) z + (7 : ℝ)) ↔ e x = allOnes 2)) ∧
    (![true,false] : BitString 2) ∈ finiteGlobalMaximizers
      (fun z => linearFitness (![1,-3] : Fin 2 → ℝ) z + 7) := by
  constructor
  · exact onePlusOne_affine_normalization (![1,-3] : Fin 2 → ℝ)
      (by intro i; fin_cases i <;> norm_num) 7
  · change ∀ y : BitString 2, _ ≤ _
    intro y
    cases h0 : y 0 <;> cases h1 : y 1 <;>
      norm_num [linearFitness, Fin.sum_univ_two, bitValueReal, h0, h1]

example :
    let w : Fin 1 → ℝ := ![-7]
    let s : ℝ := (1 - (1/2 : ℝ)) ^ (1 - 1)
    let b : ℝ := s⁻¹ * ((1 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (1/2 : ℝ)) + ((1 - 1 : ℕ) : ℝ) * Real.log (1 - (1/2 : ℝ)) + 1) /
        (((2 : ℝ) - 1) * (1/2 : ℝ)))
    runtimeSup (onePlusOneTransition (1/2 : ℝ) (fun z => linearFitness w z + (11 : ℝ))) (finiteGlobalMaximizers (fun z => linearFitness w z + (11 : ℝ))) (allOnes 1) ≤ ENNReal.ofReal b := by
  let w : Fin 1 → ℝ := ![-7]
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i ; norm_num [w]
  simpa only [Nat.cast_one, Nat.cast_ofNat] using onePlusOne_nonzeroAffine_runtimeSup_le_source_b1
    (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw 11 (allOnes 1)

example :
    let w : Fin 2 → ℝ := ![1,-3]
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    let b : ℝ := s⁻¹ * ((2 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (7/8 : ℝ)) + ((2 - 1 : ℕ) : ℝ) * Real.log (1 - (7/8 : ℝ)) + 1) /
        (((2 : ℝ) - 1) * (7/8 : ℝ)))
    runtimeSup (onePlusOneTransition (7/8 : ℝ) (fun z => linearFitness w z + (7 : ℝ))) (finiteGlobalMaximizers (fun z => linearFitness w z + (7 : ℝ))) (allZeros 2) ≤ ENNReal.ofReal b := by
  let w : Fin 2 → ℝ := ![1,-3]
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i <;> norm_num [w]
  simpa only [Nat.cast_one, Nat.cast_ofNat] using onePlusOne_nonzeroAffine_runtimeSup_le_source_b1
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 7/8) (by norm_num : (7/8 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw 7 (allZeros 2)

example :
    let w : Fin 2 → ℝ := ![1,-3]
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    let b : ℝ := s⁻¹ * ((2 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (7/8 : ℝ)) + ((2 - 1 : ℕ) : ℝ) * Real.log (1 - (7/8 : ℝ)) + (1 : ℝ)) /
        (((2 : ℝ) - 1) * (7/8 : ℝ)))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (7/8 : ℝ) (fun z => linearFitness w z + (7 : ℝ)))
        (onePlusOneTransition_stochastic (by norm_num : (0 : ℝ) ≤ 7/8) (by norm_num : (7/8 : ℝ) ≤ 1) (fun z => linearFitness w z + (7 : ℝ))) (allZeros 2))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + (7 : ℝ))) (allZeros 2)) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-(1 : ℝ))) := by
  let w : Fin 2 → ℝ := ![1,-3]
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i <;> norm_num [w]
  simpa only [Nat.cast_one, Nat.cast_ofNat] using onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 7/8) (by norm_num : (7/8 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw 7 (allZeros 2) 1 (by norm_num)

example :
    let w : Fin 2 → ℝ := ![1,-3]
    let s : ℝ := (1 - (7/8 : ℝ)) ^ (2 - 1)
    let b : ℝ := s⁻¹ * ((2 : ℝ) * (2 : ℝ) ^ 2 * s⁻¹ / ((2 : ℝ) - 1) +
      (2 : ℝ) * (Real.log (1 / (7/8 : ℝ)) + ((2 - 1 : ℕ) : ℝ) * Real.log (1 - (7/8 : ℝ)) + (2 : ℝ)) /
        (((2 : ℝ) - 1) * (7/8 : ℝ)))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (7/8 : ℝ) (fun z => linearFitness w z + (7 : ℝ)))
        (onePlusOneTransition_stochastic (by norm_num : (0 : ℝ) ≤ 7/8) (by norm_num : (7/8 : ℝ) ≤ 1) (fun z => linearFitness w z + (7 : ℝ))) ((![true,false] : BitString 2)))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + (7 : ℝ))) ((![true,false] : BitString 2))) (ENNReal.ofReal b) ≤
        ENNReal.ofReal (Real.exp (-(2 : ℝ))) := by
  let w : Fin 2 → ℝ := ![1,-3]
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i <;> norm_num [w]
  simpa only [Nat.cast_one, Nat.cast_ofNat] using onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 7/8) (by norm_num : (7/8 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) w hw 7 ((![true,false] : BitString 2)) 2 (by norm_num)


open Filter
open scoped Classical MeasureTheory ENNReal

example : ∀ᶠ n : ℕ in atTop,
    ∃ (hp0 : 0 < scaledMutationRate (7 : ℝ) n) (hp1 : scaledMutationRate (7 : ℝ) n < 1),
    let w : Fin n → ℝ := (fun i => if i.val = 0 then (-2 : ℝ) else 1)
    runtimeTailMass
      (transitionTrajectoryMeasure
        (onePlusOneTransition (scaledMutationRate (7 : ℝ) n) (fun z => linearFitness w z + (11 : ℝ)))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + (11 : ℝ))) (allZeros n))
      (transitionTrajectoryFirstHittingTime
        (finiteGlobalMaximizers (fun z => linearFitness w z + (11 : ℝ))) (allZeros n))
      (ENNReal.ofReal ((1 + ((1/4) : ℝ)) * (Real.exp (7 : ℝ) / (7 : ℝ)) * (n : ℝ) * Real.log (n : ℝ))) ≤
        ENNReal.ofReal ((1/10) : ℝ) := by
  filter_upwards [onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < (1/4))
    (by norm_num : (0 : ℝ) < (1/10))] with n hn
  obtain ⟨hp0, hp1, h⟩ := hn
  refine ⟨hp0, hp1, ?_⟩
  let w : Fin n → ℝ := (fun i => if i.val = 0 then (-2 : ℝ) else 1)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    split_ifs <;> norm_num
  exact h w hw (11 : ℝ) (allZeros n)

-- initially optimal standard scale
example : ∀ᶠ n : ℕ in atTop,
    ∃ (hp0 : 0 < scaledMutationRate (1 : ℝ) n) (hp1 : scaledMutationRate (1 : ℝ) n < 1),
    let w : Fin n → ℝ := (fun _ => (1 : ℝ))
    runtimeTailMass
      (transitionTrajectoryMeasure
        (onePlusOneTransition (scaledMutationRate (1 : ℝ) n) (fun z => linearFitness w z + ((-13) : ℝ)))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + ((-13) : ℝ))) (allOnes n))
      (transitionTrajectoryFirstHittingTime
        (finiteGlobalMaximizers (fun z => linearFitness w z + ((-13) : ℝ))) (allOnes n))
      (ENNReal.ofReal ((1 + ((1/3) : ℝ)) * (Real.exp (1 : ℝ) / (1 : ℝ)) * (n : ℝ) * Real.log (n : ℝ))) ≤
        ENNReal.ofReal ((1/20) : ℝ) := by
  filter_upwards [onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < (1/3))
    (by norm_num : (0 : ℝ) < (1/20))] with n hn
  obtain ⟨hp0, hp1, h⟩ := hn
  refine ⟨hp0, hp1, ?_⟩
  let w : Fin n → ℝ := (fun _ => (1 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    norm_num
  exact h w hw ((-13) : ℝ) (allOnes n)

example : ∀ᶠ n : ℕ in atTop,
    let w : Fin n → ℝ := (fun i => if i.val = 0 then (-2 : ℝ) else 1)
    runtimeSup (onePlusOneTransition (scaledMutationRate (7 : ℝ) n)
      (fun z => linearFitness w z + (11 : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + (11 : ℝ))) (allZeros n) ≤
      ENNReal.ofReal ((1 + ((1/4) : ℝ)) * (Real.exp (7 : ℝ) / (7 : ℝ)) * (n : ℝ) * Real.log (n : ℝ)) := by
  filter_upwards [onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < (1/4))] with n h
  let w : Fin n → ℝ := (fun i => if i.val = 0 then (-2 : ℝ) else 1)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    split_ifs <;> norm_num
  exact h w hw (11 : ℝ) (allZeros n)

example : ∀ᶠ n : ℕ in atTop,
    let w : Fin n → ℝ := (fun _ => (-7 : ℝ))
    runtimeSup (onePlusOneTransition (scaledMutationRate (1 : ℝ) n)
      (fun z => linearFitness w z + ((-13) : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + ((-13) : ℝ))) (allZeros n) ≤
      ENNReal.ofReal ((1 + ((1/3) : ℝ)) * (Real.exp (1 : ℝ) / (1 : ℝ)) * (n : ℝ) * Real.log (n : ℝ)) := by
  filter_upwards [onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < (1/3))] with n h
  let w : Fin n → ℝ := (fun _ => (-7 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    norm_num
  exact h w hw ((-13) : ℝ) (allZeros n)


open Filter Asymptotics
open scoped Classical ENNReal MeasureTheory

example :
    let p : ℕ → ℝ := (fun n => (1/2 : ℝ)*(n : ℝ)⁻¹)
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (hp0 : 0 < p n) (hp1 : p n < 1),
    let w : Fin n → ℝ := (fun i => if i.val = 0 then (1 : ℝ) else -3)
    runtimeSup (onePlusOneTransition (p n) (fun z => linearFitness w z + (11 : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + (11 : ℝ))) (allZeros n) ≤ ENNReal.ofReal ((n : ℝ)^e) ∧
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (p n) (fun z => linearFitness w z + (11 : ℝ)))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + (11 : ℝ))) (allZeros n))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + (11 : ℝ))) (allZeros n))
      (ENNReal.ofReal ((n : ℝ)^e)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
  let p : ℕ → ℝ := (fun n => (1/2 : ℝ)*(n : ℝ)⁻¹)
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hUpper : p =O[atTop] (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn hlog
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hbase : 0 ≤ Real.log (n : ℝ)/(n : ℝ) := div_nonneg (Real.log_nonneg hN1) hnR.le
    have hInv : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ)/(n : ℝ) := by
      simpa only [one_div] using div_le_div_of_nonneg_right hlog hnR.le
    have hp : 0 ≤ p n := by dsimp only [p]; positivity
    have hr : p n ≤ Real.log (n : ℝ)/(n : ℝ) := by
      have hhalf : (1/2 : ℝ)*(n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
        nlinarith only [inv_nonneg.mpr hnR.le]
      exact hhalf.trans hInv
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hbase, one_mul] using hr
  have hLower : ∀ᶠ n : ℕ in atTop, ((1/2) : ℝ)*(n : ℝ)^(-(1 : ℝ)) ≤ p n := by
    exact Filter.Eventually.of_forall (fun n => by
      simp only [p, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_one, le_refl])
  obtain ⟨e, he⟩ := onePlusOne_nonzeroAffine_polynomial_runtime_and_tail p (1 : ℝ) ((1/2) : ℝ)
    (by norm_num) hUpper hLower
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨hp0, hp1, h⟩ := hn
  refine ⟨hp0, hp1, ?_⟩
  let w : Fin n → ℝ := (fun i => if i.val = 0 then (1 : ℝ) else -3)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    split_ifs <;> norm_num
  exact h w hw (11 : ℝ) (allZeros n)

example :
    let p : ℕ → ℝ := (fun n => (1/2 : ℝ)*(Real.log (n : ℝ)/(n : ℝ)))
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (hp0 : 0 < p n) (hp1 : p n < 1),
    let w : Fin n → ℝ := (fun i => if i.val = 0 then (1 : ℝ) else -3)
    runtimeSup (onePlusOneTransition (p n) (fun z => linearFitness w z + ((-7) : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + ((-7) : ℝ))) (allOnes n) ≤ ENNReal.ofReal ((n : ℝ)^e) ∧
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (p n) (fun z => linearFitness w z + ((-7) : ℝ)))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + ((-7) : ℝ))) (allOnes n))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + ((-7) : ℝ))) (allOnes n))
      (ENNReal.ofReal ((n : ℝ)^e)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
  let p : ℕ → ℝ := (fun n => (1/2 : ℝ)*(Real.log (n : ℝ)/(n : ℝ)))
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hUpper : p =O[atTop] (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn hlog
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hbase : 0 ≤ Real.log (n : ℝ)/(n : ℝ) := div_nonneg (Real.log_nonneg hN1) hnR.le
    have hInv : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ)/(n : ℝ) := by
      simpa only [one_div] using div_le_div_of_nonneg_right hlog hnR.le
    have hp : 0 ≤ p n := by dsimp only [p]; positivity
    have hr : p n ≤ Real.log (n : ℝ)/(n : ℝ) := by
      dsimp only [p]
      nlinarith only [hbase]
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hbase, one_mul] using hr
  have hLower : ∀ᶠ n : ℕ in atTop, ((1/2) : ℝ)*(n : ℝ)^(-(1 : ℝ)) ≤ p n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn hlog
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd := div_le_div_of_nonneg_right hlog hnR
    have hm := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 1/2)
    simpa only [p, Real.rpow_neg hnR, Real.rpow_one, one_div] using hm
  obtain ⟨e, he⟩ := onePlusOne_nonzeroAffine_polynomial_runtime_and_tail p (1 : ℝ) ((1/2) : ℝ)
    (by norm_num) hUpper hLower
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨hp0, hp1, h⟩ := hn
  refine ⟨hp0, hp1, ?_⟩
  let w : Fin n → ℝ := (fun i => if i.val = 0 then (1 : ℝ) else -3)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    split_ifs <;> norm_num
  exact h w hw ((-7) : ℝ) (allOnes n)

example :
    let p : ℕ → ℝ := (fun n => ((n : ℝ)^2)⁻¹)
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (hp0 : 0 < p n) (hp1 : p n < 1),
    let w : Fin n → ℝ := (fun _ => (-2 : ℝ))
    runtimeSup (onePlusOneTransition (p n) (fun z => linearFitness w z + (3 : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + (3 : ℝ))) (allZeros n) ≤ ENNReal.ofReal ((n : ℝ)^e) ∧
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (p n) (fun z => linearFitness w z + (3 : ℝ)))
        (onePlusOneTransition_stochastic hp0.le hp1.le (fun z => linearFitness w z + (3 : ℝ))) (allZeros n))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + (3 : ℝ))) (allZeros n))
      (ENNReal.ofReal ((n : ℝ)^e)) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
  let p : ℕ → ℝ := (fun n => ((n : ℝ)^2)⁻¹)
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hUpper : p =O[atTop] (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn hlog
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hbase : 0 ≤ Real.log (n : ℝ)/(n : ℝ) := div_nonneg (Real.log_nonneg hN1) hnR.le
    have hInv : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ)/(n : ℝ) := by
      simpa only [one_div] using div_le_div_of_nonneg_right hlog hnR.le
    have hp : 0 ≤ p n := by dsimp only [p]; positivity
    have hr : p n ≤ Real.log (n : ℝ)/(n : ℝ) := by
      have hNsq : (n : ℝ) ≤ (n : ℝ)^2 := by
        nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr hN1)]
      have hi : ((n : ℝ)^2)⁻¹ ≤ (n : ℝ)⁻¹ := by
        rw [← one_div, ← one_div]
        apply (div_le_div_iff₀ (sq_pos_of_pos hnR) hnR).2
        nlinarith only [hNsq]
      exact hi.trans hInv
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hbase, one_mul] using hr
  have hLower : ∀ᶠ n : ℕ in atTop, (1 : ℝ)*(n : ℝ)^(-(2 : ℝ)) ≤ p n := by
    exact Filter.Eventually.of_forall (fun n => by
      simp only [p, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, one_mul, le_refl])
  obtain ⟨e, he⟩ := onePlusOne_nonzeroAffine_polynomial_runtime_and_tail p (2 : ℝ) (1 : ℝ)
    (by norm_num) hUpper hLower
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨hp0, hp1, h⟩ := hn
  refine ⟨hp0, hp1, ?_⟩
  let w : Fin n → ℝ := (fun _ => (-2 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    dsimp only [w]
    norm_num
  exact h w hw (3 : ℝ) (allZeros n)




open ECRuntime MeasureTheory
open scoped BigOperators Classical

example :
    let w : Fin 4 → ℝ := (![1,-3,2,-4] : Fin 4 → ℝ)
    runtimeSup (onePlusOneTransition (standardMutationRate 4) (fun z => linearFitness w z + (7 : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + (7 : ℝ))) (allZeros 4) ≤
      ENNReal.ofReal ((Real.exp 1 * (4 : ℝ)) * (Real.log (4 : ℝ) + 2)) := by
  let w : Fin 4 → ℝ := (![1,-3,2,-4] : Fin 4 → ℝ)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  simpa only [Nat.cast_ofNat] using onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1
    (by decide : 4 ≤ 4) w hw (7 : ℝ) (allZeros 4)

example :
    let w : Fin 5 → ℝ := (fun _ : Fin 5 => (-7 : ℝ))
    runtimeSup (onePlusOneTransition (standardMutationRate 5) (fun z => linearFitness w z + ((-11) : ℝ)))
      (finiteGlobalMaximizers (fun z => linearFitness w z + ((-11) : ℝ))) (allOnes 5) ≤
      ENNReal.ofReal ((Real.exp 1 * (5 : ℝ)) * (Real.log (5 : ℝ) + 2)) := by
  let w : Fin 5 → ℝ := (fun _ : Fin 5 => (-7 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    norm_num [w]
  simpa only [Nat.cast_ofNat] using onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1
    (by decide : 4 ≤ 5) w hw ((-11) : ℝ) (allOnes 5)

example :
    let w : Fin 4 → ℝ := (![1,-3,2,-4] : Fin 4 → ℝ)
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (standardMutationRate 4) (fun z => linearFitness w z + (7 : ℝ)))
        (onePlusOneTransition_stochastic (standardMutationRate_mem_unitInterval_linear (by decide : 2 ≤ 4)).1
          (standardMutationRate_mem_unitInterval_linear (by decide : 2 ≤ 4)).2 (fun z => linearFitness w z + (7 : ℝ))) (allZeros 4))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + (7 : ℝ))) (allZeros 4))
      (ENNReal.ofReal ((Real.exp 1 * (4 : ℝ)) * (Real.log (4 : ℝ) + 1 + ((1/2) : ℝ)) + 1)) ≤
        ENNReal.ofReal (Real.exp (-((1/2) : ℝ))) := by
  let w : Fin 4 → ℝ := (![1,-3,2,-4] : Fin 4 → ℝ)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  simpa only [Nat.cast_ofNat] using onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1
    (by decide : 4 ≤ 4) w hw (7 : ℝ) (allZeros 4) ((1/2) : ℝ) (by norm_num)

example :
    let w : Fin 4 → ℝ := (fun _ : Fin 4 => (-2 : ℝ))
    runtimeTailMass
      (transitionTrajectoryMeasure (onePlusOneTransition (standardMutationRate 4) (fun z => linearFitness w z + ((-3) : ℝ)))
        (onePlusOneTransition_stochastic (standardMutationRate_mem_unitInterval_linear (by decide : 2 ≤ 4)).1
          (standardMutationRate_mem_unitInterval_linear (by decide : 2 ≤ 4)).2 (fun z => linearFitness w z + ((-3) : ℝ))) (allZeros 4))
      (transitionTrajectoryFirstHittingTime (finiteGlobalMaximizers (fun z => linearFitness w z + ((-3) : ℝ))) (allZeros 4))
      (ENNReal.ofReal ((Real.exp 1 * (4 : ℝ)) * (Real.log (4 : ℝ) + 1 + (2 : ℝ)) + 1)) ≤
        ENNReal.ofReal (Real.exp (-(2 : ℝ))) := by
  let w : Fin 4 → ℝ := (fun _ : Fin 4 => (-2 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    norm_num [w]
  simpa only [Nat.cast_ofNat] using onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1
    (by decide : 4 ≤ 4) w hw ((-3) : ℝ) (allZeros 4) (2 : ℝ) (by norm_num)


open ECRuntime
open scoped BigOperators Classical

example :
    let w := (![1,-3,2] : Fin 3 → ℝ)
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^3) / (1/100 : ℝ)) ≤
      ((2 : ENNReal)^3)⁻¹ * ∑ x : BitString 3,
        runtimeSup (onePlusOneTransition (1/100 : ℝ) (fun y => linearFitness w y + (7 : ℝ)))
          (finiteGlobalMaximizers (fun y => linearFitness w y + (7 : ℝ))) x := by
  let w := (![1,-3,2] : Fin 3 → ℝ)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  exact onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate
    (by norm_num : 0 < (1/100 : ℝ)) (by norm_num : (1/100 : ℝ) < 1) w hw (7 : ℝ)

example :
    let w := (fun _ : Fin 2 => (-2 : ℝ))
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^2) / (3/4 : ℝ)) ≤
      ((2 : ENNReal)^2)⁻¹ * ∑ x : BitString 2,
        runtimeSup (onePlusOneTransition (3/4 : ℝ) (fun y => linearFitness w y + (-3 : ℝ)))
          (finiteGlobalMaximizers (fun y => linearFitness w y + (-3 : ℝ))) x := by
  let w := (fun _ : Fin 2 => (-2 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  exact onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate
    (by norm_num : 0 < (3/4 : ℝ)) (by norm_num : (3/4 : ℝ) < 1) w hw (-3 : ℝ)

example :
    let w := (![1,-3,2] : Fin 3 → ℝ)
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^3) / (1-(1/4 : ℝ))^3) ≤
      ((2 : ENNReal)^3)⁻¹ * ∑ x : BitString 3,
        runtimeSup (onePlusOneTransition (1/4 : ℝ) (fun y => linearFitness w y + (7 : ℝ)))
          (finiteGlobalMaximizers (fun y => linearFitness w y + (7 : ℝ))) x := by
  let w := (![1,-3,2] : Fin 3 → ℝ)
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  exact onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival
    (by norm_num : 0 < (1/4 : ℝ)) (by norm_num : (1/4 : ℝ) ≤ 1/2) w hw (7 : ℝ)

example :
    let w := (fun _ : Fin 2 => (-2 : ℝ))
    ENNReal.ofReal ((1 - 1 / (2 : ℝ)^2) / (1-(1/2 : ℝ))^2) ≤
      ((2 : ENNReal)^2)⁻¹ * ∑ x : BitString 2,
        runtimeSup (onePlusOneTransition (1/2 : ℝ) (fun y => linearFitness w y + (-3 : ℝ)))
          (finiteGlobalMaximizers (fun y => linearFitness w y + (-3 : ℝ))) x := by
  let w := (fun _ : Fin 2 => (-2 : ℝ))
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [w]
  exact onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ≤ 1/2) w hw (-3 : ℝ)

open ECRuntime Filter MeasureTheory
open scoped BigOperators Classical

example :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (2 * (n : ℝ)^(3 : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (Real.exp (-(n : ℝ)))
            (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y + 7))
            (finiteGlobalMaximizers (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y + 7)) x := by
  let p : ℕ → ℝ := fun n => Real.exp (-(n : ℝ))
  have hdom : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n < 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine ⟨Real.exp_pos _, ?_⟩
    apply Real.exp_lt_one_iff.mpr
    have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith only [hN]
  have htiny (C : ℝ) (_hC : 0 < C) : Asymptotics.IsLittleO atTop p
      (fun n : ℕ => (n : ℝ)^(-C)) := by
    have hh := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-C)).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [p, Function.comp_def, neg_one_mul] using hh
  have hall := onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean p hdom htiny
    2 3 (by norm_num) (by norm_num)
  filter_upwards [hall] with n hn
  exact hn (fun _ => (-2 : ℝ)) (by intro i; norm_num) 7
example :
    ∀ᶠ n : ℕ in atTop,
      0 < ENNReal.ofReal (2 * (n : ℝ)^(3 : ℝ)) ∧
      ENNReal.ofReal (2 * (n : ℝ)^(3 : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (if Even n then (1/4 : ℝ) else 7/8)
            (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y + 7))
            (finiteGlobalMaximizers (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y + 7)) x := by
  let p : ℕ → ℝ := fun n => if Even n then 1/4 else 7/8
  have hlarge : Tendsto (fun n : ℕ => (n : ℝ)*p n/Real.log (n : ℝ)) atTop atTop := by
    have hsmall : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (nhds (0 : ℝ)) := by
      have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
      simpa only [Function.comp_def, id_eq] using hh
    have hpos : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ)/(n : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      exact div_pos (Real.log_pos hN) (lt_trans zero_lt_one hN)
    have hwithin : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr ⟨hsmall, hpos⟩
    have hinv := hwithin.inv_tendsto_nhdsGT_zero
    have hbase : Tendsto (fun n : ℕ => (n : ℝ)/(4*Real.log (n : ℝ))) atTop atTop := by
      have hh := hinv.atTop_mul_const (by norm_num : (0 : ℝ) < 1/4)
      apply hh.congr'
      filter_upwards [] with n
      change (Real.log (n : ℝ)/(n : ℝ))⁻¹*(1/4) = (n : ℝ)/(4*Real.log (n : ℝ))
      rw [inv_div]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    have hpLow (n : ℕ) : (1/4 : ℝ) ≤ p n := by dsimp only [p]; split_ifs <;> norm_num
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hbase.eventually (eventually_ge_atTop b), eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    apply hn.trans
    have hm := mul_le_mul_of_nonneg_left (hpLow n) hN.le
    have hd := div_le_div_of_nonneg_right hm hL.le
    have he : (n : ℝ)/(4*Real.log (n : ℝ)) = ((n : ℝ)*(1/4))/Real.log (n : ℝ) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    rw [he]
    exact hd
  have hdom : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n < 1 := by
    filter_upwards [] with n
    dsimp only [p]
    split_ifs <;> norm_num
  have hall := onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean p hdom hlarge 2 3 (by norm_num)
  filter_upwards [hall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity), hn (fun _ => (-2 : ℝ)) (by intro i; norm_num) 7⟩

open ECRuntime MeasureTheory Filter
open scoped BigOperators ENNReal Classical

example (t : ℕ) :
    minOneMaxSurvival 0 t (bitStringXor (allOnes 1) (allZeros 1)) ≤
      finiteLevelSurvival (onePlusOneTransition 0 (fun _ : BitString 1 => (0 : ℝ)))
        ({allOnes 1} : Set (BitString 1))ᶜ t (allZeros 1) :=
  minOneMaxSurvival_le_onePlusOne_target_survival (by norm_num) (by norm_num) _ _ t _

example :
    ((2 : ENNReal)^3)⁻¹ * (∑ x : BitString 3,
      runtimeSup (onePlusOneTransition (1/4 : ℝ) (fun y : BitString 3 => -(oneCount y : ℝ)))
        {allZeros 3} x) ≤
    ((2 : ENNReal)^3)⁻¹ * (∑ x : BitString 3,
      runtimeSup (onePlusOneTransition (1/4 : ℝ)
        (fun y => linearFitness (![(-1),(-3),(-2)] : Fin 3 → ℝ) y+7)) {allZeros 3} x) :=
  minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean
    (by norm_num) (by norm_num) _ _

example :
    (∫⁻ path : ℕ → BitString 1,
      transitionTrajectoryFirstHittingTime ({allZeros 1} : Set (BitString 1)) (path 0) path
      ∂uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 1)
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) 0) =
    ((2 : ENNReal)^1)⁻¹ * ∑ x : BitString 1,
      runtimeSup (onePlusOneTransition 0 (fun y : BitString 1 => -(oneCount y : ℝ))) {allZeros 1} x :=
  minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime (by norm_num) (by norm_num)

example :
    (∫⁻ path : ℕ → BitString 2,
      transitionTrajectoryFirstHittingTime ({allZeros 2} : Set (BitString 2)) (path 0) path
      ∂uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy 2)
        (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1) 0) =
    ((2 : ENNReal)^2)⁻¹ * ∑ x : BitString 2,
      runtimeSup (onePlusOneTransition (1/4 : ℝ) (fun y : BitString 2 => -(oneCount y : ℝ))) {allZeros 2} x :=
  minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime (by norm_num) (by norm_num)

example :
    ∀ᶠ n : ℕ in atTop,
      0 < ENNReal.ofReal (((1-(1/2 : ℝ)))*(Real.exp 2/2)*(n : ℝ)*Real.log (n : ℝ)) ∧
      ENNReal.ofReal (((1-(1/2 : ℝ)))*(Real.exp 2/2)*(n : ℝ)*Real.log (n : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition (2/(n : ℝ))
            (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y+7))
            (finiteGlobalMaximizers (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y+7)) x := by
  have hall := onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower
    2 (1/2) (by norm_num) (by norm_num)
  filter_upwards [hall, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  exact hn (fun _ => (-2 : ℝ)) (by intro i; norm_num) 7

open ECRuntime MeasureTheory Filter
open scoped BigOperators ENNReal Classical

example :
    ∀ᶠ n : ℕ in atTop,
      let p := if Even n then 1/(2*(n : ℝ)) else 2/(n : ℝ)
      0 < ENNReal.ofReal ((1-(1/10 : ℝ))*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ∧
      ENNReal.ofReal ((1-(1/10 : ℝ))*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition p (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y+7))
            (finiteGlobalMaximizers (fun y => linearFitness (fun _ : Fin n => (-2 : ℝ)) y+7)) x := by
  have hall := onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower (1/10) (by norm_num)
  filter_upwards [hall,eventually_ge_atTop (3 : ℕ)] with n hn hn3
  have hN : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let p : ℝ := if Even n then 1/(2*(n : ℝ)) else 2/(n : ℝ)
  have hp0 : 0 < p := by dsimp only [p]; split_ifs <;> positivity
  have hp1 : p < 1 := by
    dsimp only [p]
    split_ifs
    · exact (div_lt_one (by positivity)).mpr (by linarith)
    · exact (div_lt_one (by linarith)).mpr hN
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity),
    hn p hp0 hp1 (fun _ => (-2 : ℝ)) (by intro i; norm_num) 7⟩

example :
    ∀ᶠ n : ℕ in atTop,
      let p := if Even n then 3*Real.log (n : ℝ)/(n : ℝ) else (7/8 : ℝ)
      ENNReal.ofReal ((1-(1/2 : ℝ))*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ≤
        ((2 : ENNReal)^n)⁻¹ * ∑ x : BitString n,
          runtimeSup (onePlusOneTransition p (fun y => linearFitness (fun _ : Fin n => (1 : ℝ)) y-3))
            (finiteGlobalMaximizers (fun y => linearFitness (fun _ : Fin n => (1 : ℝ)) y-3)) x := by
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower
    (1/2) (by norm_num),hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/6)),
    eventually_ge_atTop (2 : ℕ)] with n hn hsmall hn2
  have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  let p : ℝ := if Even n then 3*Real.log (n : ℝ)/(n : ℝ) else (7/8 : ℝ)
  have hp0 : 0 < p := by dsimp only [p]; split_ifs <;> positivity
  have hp1 : p < 1 := by
    dsimp only [p]
    split_ifs
    · rw [mul_div_assoc]
      linarith only [hsmall]
    · norm_num
  exact hn p hp0 hp1 (fun _ => (1 : ℝ)) (by intro i; norm_num) (-3)

example :
    ∀ᶠ n : ℕ in atTop, ∃ (hp0 : 0 < 3*Real.log (n : ℝ)/(n : ℝ))
      (hp1 : 3*Real.log (n : ℝ)/(n : ℝ) ≤ 1),
      ENNReal.ofReal ((1-(1/10 : ℝ))*Real.exp 1*(n : ℝ)*Real.log (n : ℝ)) ≤
        ∫⁻ path : ℕ → BitString n,
          transitionTrajectoryFirstHittingTime ({allZeros n} : Set (BitString n)) (path 0) path
          ∂uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0.le hp1 (n^2) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [mutationBased_uniformRate_eventual_optimalMeanLower 2 (1/10) 2
    (by norm_num) (by norm_num),hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/6)),
    eventually_ge_atTop (2 : ℕ)] with n hn hsmall hn2
  have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hN
  have hp0 : 0 < 3*Real.log (n : ℝ)/(n : ℝ) := by positivity
  have hhalf : 3*Real.log (n : ℝ)/(n : ℝ) ≤ 1/2 := by
    rw [mul_div_assoc]
    linarith only [hsmall]
  have hp1 : 3*Real.log (n : ℝ)/(n : ℝ) ≤ 1 := by linarith only [hhalf]
  refine ⟨hp0,hp1,hn _ hp0 hhalf (minimumCountHistoryPolicy n) (allZeros n) (n^2) ?_⟩
  have hsq : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hN]
  push_cast
  nlinarith only [hsq]

end ECRuntimeTest
