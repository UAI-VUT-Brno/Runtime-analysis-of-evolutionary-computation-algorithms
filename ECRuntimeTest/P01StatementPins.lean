import ECRuntimeTest.P01AxiomAudit
import ECRuntime.LeadingOnesFiniteStationaryRate
import ECRuntime.LeadingOnesOptimalRate
import ECRuntime.AdaptiveLeadingOnesSourceRecurrence
import ECRuntime.AdaptiveLeadingOnesJointSuffix
import ECRuntime.AdaptiveLeadingOnesScoreFiberRuntime
import ECRuntime.AdaptiveLeadingOnesScoreFiberEntry
import ECRuntime.LeadingOnesOptimalAdaptiveAsymptotics
import ECRuntime.LeadingOnesOptimalAdaptiveSchedule

/-! P01 compiler-generated exact type/axiom pins, including the six
preserved public interfaces. Endpoint, finiteness and actual-runtime witnesses
follow. Expected messages must not be edited to accommodate a changed theorem. -/

/-- info: @ECRuntime.leadingOnesAdaptive_boundaryRuntime_ne_top_of_pos_exitMass : ∀ {n : ℕ} (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ (i : Fin n) (x : ECRuntime.BitString n),
        ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate)
            (ECRuntime.potentialTarget (ECRuntime.leadingOnesBoundaryPotential i)) x ≠
          ⊤
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_boundaryRuntime_ne_top_of_pos_exitMass


/-- info: @ECRuntime.leadingOnesAdaptive_eventuallyCrossesBoundary_ae_of_pos_exitMass : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1),
  (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
    ∀ (i : Fin n) (x : ECRuntime.BitString n),
      (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
          (ECRuntime.leadingOnesEventuallyCrossesBoundarySet i x) =
        1
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_eventuallyCrossesBoundary_ae_of_pos_exitMass


/-- info: @ECRuntime.leadingOnesAdaptive_firstCrossingTotal_eq_one_of_pos_exitMass : ∀ {n : ℕ} (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ (i : Fin n), ECRuntime.leadingOnesAdaptiveEventualFirstCrossingTotalMass rate i = 1
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_firstCrossingTotal_eq_one_of_pos_exitMass


/-- info: @ECRuntime.leadingOnesAdaptive_eventualExactEntry_half_of_pos_exitMass : ∀ {n : ℕ} (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ (i : Fin n), ECRuntime.leadingOnesAdaptiveEventualFirstCrossingExactMass rate i = 1 / 2
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_eventualExactEntry_half_of_pos_exitMass


/-- info: ECRuntime.leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) (i : Fin n),
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ x,
        ∑' (k : ℕ),
          (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
            {path |
              ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path k) = ↑i ∧
                ∀ s < k, ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path s) ≠ ↑i} =
    ECRuntime.leadingOnesAdaptiveEventualFirstCrossingExactMass rate i
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry


/-- info: @ECRuntime.leadingOnesAdaptive_levelResidenceGeometricSeries_of_pos_exitMass : ∀ {n : ℕ} (rate : ℕ → ℝ) (i : Fin n),
  0 ≤ rate ↑i →
    rate ↑i ≤ 1 →
      0 < rate ↑i * (1 - rate ↑i) ^ ↑i →
        ∑' (t : ℕ), ENNReal.ofReal (1 - rate ↑i * (1 - rate ↑i) ^ ↑i) ^ t =
          ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_levelResidenceGeometricSeries_of_pos_exitMass


/-- info: ECRuntime.leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) (x : ECRuntime.BitString n) (i : Fin n),
  0 < rate ↑i * (1 - rate ↑i) ^ ↑i →
    ∑' (t : ℕ),
        (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
          {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path t) = ↑i} =
      (∑' (k : ℕ),
          (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
            {path |
              ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path k) = ↑i ∧
                ∀ s < k, ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path s) ≠ ↑i}) *
        ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence


/-- info: ECRuntime.leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) (i : Fin n),
  0 < rate ↑i * (1 - rate ↑i) ^ ↑i →
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ∑' (t : ℕ),
            (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
              {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path t) = ↑i} =
      ECRuntime.leadingOnesAdaptiveEventualFirstCrossingExactMass rate i *
        ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence


/-- info: ECRuntime.leadingOnesAdaptive_uniformOccupation_eq_halfResidence_of_pos_exitMass : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1),
  (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
    ∀ (i : Fin n),
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x,
            ∑' (t : ℕ),
              (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
                {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path t) = ↑i} =
        1 / 2 * ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_uniformOccupation_eq_halfResidence_of_pos_exitMass


/-- info: ECRuntime.leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x, ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate) (ECRuntime.leadingOnesTarget n) x =
        ∑ i, 1 / 2 * ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass


/-- info: ECRuntime.leadingOnesAdaptive_locallyOptimal_exitMass_pos : ∀ (j : ℕ),
  0 < ECRuntime.leadingOnesLocallyOptimalSchedule j * (1 - ECRuntime.leadingOnesLocallyOptimalSchedule j) ^ j
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_locallyOptimal_exitMass_pos


/-- info: ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)],
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ x,
        ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
          (ECRuntime.leadingOnesTarget n) x =
    ENNReal.ofReal (1 / 2 * ∑ i, ↑(↑i + 1) ^ (↑i + 1) / ↑↑i ^ ↑i)
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum


/-- info: @ECRuntime.proposed_leadingOnesAdaptive_boundaryRuntime_ne_top : ∀ {n : ℕ} (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 < rate j ∧ rate j < 1) →
    ∀ (i : Fin n) (x : ECRuntime.BitString n),
      ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate)
          (ECRuntime.potentialTarget (ECRuntime.leadingOnesBoundaryPotential i)) x ≠
        ⊤
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_boundaryRuntime_ne_top


/-- info: @ECRuntime.proposed_leadingOnesAdaptive_firstCrossingTotal_eq_one : ∀ {n : ℕ} (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 < rate j ∧ rate j < 1) →
    ∀ (i : Fin n), ECRuntime.leadingOnesAdaptiveEventualFirstCrossingTotalMass rate i = 1
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_firstCrossingTotal_eq_one


/-- info: ECRuntime.proposed_leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 < rate j ∧ rate j < 1) (i : Fin n),
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ x,
        ∑' (k : ℕ),
          (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
            {path |
              ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path k) = ↑i ∧
                ∀ s < k, ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path s) ≠ ↑i} =
    ECRuntime.leadingOnesAdaptiveEventualFirstCrossingExactMass rate i
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry


/-- info: ECRuntime.proposed_leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 < rate j ∧ rate j < 1) (x : ECRuntime.BitString n) (i : Fin n),
  ∑' (t : ℕ),
      (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
        {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path t) = ↑i} =
    (∑' (k : ℕ),
        (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
          {path |
            ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path k) = ↑i ∧
              ∀ s < k, ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path s) ≠ ↑i}) *
      ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence


/-- info: ECRuntime.proposed_leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hinterior : ∀ j ≤ n, 0 < rate j ∧ rate j < 1) (i : Fin n),
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ x,
        ∑' (t : ℕ),
          (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ x)
            {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState x path t) = ↑i} =
    ECRuntime.leadingOnesAdaptiveEventualFirstCrossingExactMass rate i * ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence


/-- info: ECRuntime.proposed_leadingOnesAdaptive_uniformRuntime_eq_halfExitSum : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 < rate j ∧ rate j < 1) →
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x, ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate) (ECRuntime.leadingOnesTarget n) x =
      ∑ i, 1 / 2 * ENNReal.ofReal (rate ↑i * (1 - rate ↑i) ^ ↑i)⁻¹
-/
#guard_msgs in
#check @ECRuntime.proposed_leadingOnesAdaptive_uniformRuntime_eq_halfExitSum


/-- info: ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto : Filter.Tendsto
  (fun n =>
    ((↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x,
            ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
              (ECRuntime.leadingOnesTarget n) x).toReal /
      ↑n ^ 2)
  Filter.atTop (nhds (Real.exp 1 / 4))
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto


/-- info: ECRuntime.leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal : ∀ (n : ℕ) (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
            (ECRuntime.leadingOnesTarget n) x ≤
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x, ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate) (ECRuntime.leadingOnesTarget n) x
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal


/-- info: ECRuntime.leadingOnesAdaptive_optimalCoefficient_lt_fixedRate : ∀ (c : ℝ),
  0 < c → Real.exp 1 / 4 < ECRuntime.leadingOnesFixedRateCoefficient c
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimalCoefficient_lt_fixedRate


/-- info: ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale : ∀ (c : ℝ),
  0 < c →
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x,
            ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
              (ECRuntime.leadingOnesTarget n) x <
        (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x,
            ECRuntime.runtimeSup
              (ECRuntime.onePlusOneTransition (ECRuntime.scaledMutationRate c n) ECRuntime.leadingOnesReal)
              (ECRuntime.leadingOnesTarget n) x
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale


/-- info: ECRuntime.leadingOnesAdaptive_optimalCoefficient_numerical_enclosure : 6795 / 10000 < Real.exp 1 / 4 ∧
  Real.exp 1 / 4 < 6796 / 10000 ∧ round (100 * (Real.exp 1 / 4)) = 68
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimalCoefficient_numerical_enclosure


/-- info: ECRuntime.leadingOnes_fixedRate_optimum_numerical_enclosure : ∃ c,
  1593 / 1000 < c ∧
    c < 797 / 500 ∧
      (2 - c) * Real.exp c = 2 ∧
        (∀ (d : ℝ), 0 < d → ECRuntime.leadingOnesFixedRateCoefficient c ≤ ECRuntime.leadingOnesFixedRateCoefficient d) ∧
          771 / 1000 < ECRuntime.leadingOnesFixedRateCoefficient c ∧
            ECRuntime.leadingOnesFixedRateCoefficient c < 773 / 1000 ∧
              round (100 * c) = 159 ∧ round (100 * ECRuntime.leadingOnesFixedRateCoefficient c) = 77
-/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_optimum_numerical_enclosure


/-- info: ECRuntime.leadingOnes_fixedRate_optimum_relativeImprovement_bounds : ∃ c,
  0 < c ∧
    (2 - c) * Real.exp c = 2 ∧
      (∀ (d : ℝ), 0 < d → ECRuntime.leadingOnesFixedRateCoefficient c ≤ ECRuntime.leadingOnesFixedRateCoefficient d) ∧
        1 / 10 <
            (ECRuntime.leadingOnesFixedRateCoefficient 1 - ECRuntime.leadingOnesFixedRateCoefficient c) /
              ECRuntime.leadingOnesFixedRateCoefficient 1 ∧
          (ECRuntime.leadingOnesFixedRateCoefficient 1 - ECRuntime.leadingOnesFixedRateCoefficient c) /
              ECRuntime.leadingOnesFixedRateCoefficient 1 <
            11 / 100
-/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_optimum_relativeImprovement_bounds


/-- info: ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds : ∀ (n : ℕ)
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)],
  ENNReal.ofReal (Real.exp 1 * (↑n ^ 2 - ↑n) / 4) ≤
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
            (ECRuntime.leadingOnesTarget n) x ∧
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition ECRuntime.leadingOnesLocallyOptimalSchedule)
            (ECRuntime.leadingOnesTarget n) x ≤
      ENNReal.ofReal (Real.exp 1 * (↑n ^ 2 + ↑n) / 4)
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds


/-- info: ECRuntime.leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve : ∃ c,
  0 < c ∧
    (∀ (d : ℝ), 0 < d → ECRuntime.leadingOnesFixedRateCoefficient c ≤ ECRuntime.leadingOnesFixedRateCoefficient d) ∧
      round
          (100 *
            ((ECRuntime.leadingOnesFixedRateCoefficient c - Real.exp 1 / 4) /
              ECRuntime.leadingOnesFixedRateCoefficient c)) =
        12
-/
#guard_msgs in
#check @ECRuntime.leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve


/-- info: @ECRuntime.leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1),
  (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
    ∀ (ell : ℕ) (r : Fin n),
      ell < ↑r →
        (↑(Fintype.card { x // ECRuntime.leadingOnes x = ell }))⁻¹ *
            ∑ x,
              ∑' (t : ℕ),
                (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ ↑x)
                  (ECRuntime.proposed_leadingOnesAdaptive_firstVisitAtTimeSet (↑x) r t) =
          1 / 2
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half


/-- info: @ECRuntime.adaptiveFirstCrossing_fixedInitial_tsum_one : ∀ {n : ℕ} [inst : MeasurableSpace (ECRuntime.BitString n)]
  [MeasurableSingletonClass (ECRuntime.BitString n)] (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ (i : Fin n) (x : ECRuntime.BitString n),
        ∑' (t : ℕ), ENNReal.ofReal (ECRuntime.leadingOnesAdaptiveFixedInitialFirstCrossingMass rate i x) = 1
-/
#guard_msgs in
#check @ECRuntime.adaptiveFirstCrossing_fixedInitial_tsum_one


/-- info: @ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_eq : ∀ {n : ℕ} [inst : MeasurableSpace (ECRuntime.BitString n)]
  [MeasurableSingletonClass (ECRuntime.BitString n)] (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ ell < n,
        (↑(Fintype.card { x // ECRuntime.leadingOnes x = ell }))⁻¹ *
            ∑ x,
              ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate) (ECRuntime.leadingOnesTarget n) ↑x =
          ENNReal.ofReal
            ((rate ell * (1 - rate ell) ^ ell)⁻¹ + ∑ r, if ell < ↑r then (2 * (rate ↑r * (1 - rate ↑r) ^ ↑r))⁻¹ else 0)
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_eq


/-- info: @ECRuntime.leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (rate : ℕ → ℝ) (hrate : ∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) (t ell : ℕ),
  ell < n →
    ∀ (x : ECRuntime.BitString n),
      ECRuntime.leadingOnes x = ell →
        ↑(Fintype.card { y // ECRuntime.leadingOnes y = ell }) *
            ((↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
              ∑ z,
                (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ z)
                  {path | ECRuntime.transitionTrajectoryState z path t = x}) =
          (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
            ∑ z,
              (ECRuntime.transitionTrajectoryMeasure (ECRuntime.leadingOnesAdaptiveTransition rate) ⋯ z)
                {path | ECRuntime.leadingOnes (ECRuntime.transitionTrajectoryState z path t) = ell}
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint


/-- info: @ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_recurrence : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (rate : ℕ → ℝ),
  (∀ j ≤ n, 0 ≤ rate j ∧ rate j ≤ 1) →
    (∀ j < n, 0 < rate j * (1 - rate j) ^ j) →
      ∀ (i : ℕ),
        0 < i →
          i ≤ n →
            have T := fun j =>
              (↑(Fintype.card { x // ECRuntime.leadingOnes x = n - j }))⁻¹ *
                ∑ x,
                  ECRuntime.runtimeSup (ECRuntime.leadingOnesAdaptiveTransition rate) (ECRuntime.leadingOnesTarget n)
                    ↑x;
            T 0 = 0 ∧
              T i = ENNReal.ofReal (rate (n - i) * (1 - rate (n - i)) ^ (n - i))⁻¹ + ∑ j, (1 / 2) ^ (i - ↑j) * T ↑j
-/
#guard_msgs in
#check @ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_recurrence


/-- info: ECRuntime.leadingOnes_fixedRate_finite_hasDerivAt : ∀ (n : ℕ),
  1 ≤ n →
    ∀ (p : ℝ),
      0 < p →
        p < 1 →
          HasDerivAt (ECRuntime.leadingOnesUniformExpectedRuntimeFormula n)
            (((↑n + 1) * p - 2 + (2 - p) * (1 - p) ^ n) / (2 * p ^ 3 * (1 - p) ^ n)) p -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_finite_hasDerivAt


/-- info: ECRuntime.leadingOnes_fixedRate_finite_stationary_exists : ∀ (n : ℕ),
  2 ≤ n →
    ∃ p,
      0 < p ∧
        p < 1 ∧
          1 < ↑n * p ∧
            ↑n * p < 2 ∧
              (↑n + 1) * p - 2 + (2 - p) * (1 - p) ^ n = 0 ∧
                deriv (ECRuntime.leadingOnesUniformExpectedRuntimeFormula n) p = 0 -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_finite_stationary_exists



/-- info: ECRuntime.leadingOnes_fixedRate_finite_unique_minimum : ∀ (n : ℕ),
  2 ≤ n →
    have M := fun p =>
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p ECRuntime.leadingOnesReal)
            (ECRuntime.leadingOnesTarget n) x;
    ∃ r, 0 < r ∧ r < 1 ∧ 1 < ↑n * r ∧ ↑n * r < 2 ∧ ∀ (p : ℝ), 0 < p → p < 1 → p ≠ r → M r < M p -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_finite_unique_minimum



/-- info: ECRuntime.leadingOnes_fixedRate_finite_optima_scaled_tendsto : have M := fun n p =>
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
    ∑ x,
      ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p ECRuntime.leadingOnesReal) (ECRuntime.leadingOnesTarget n)
        x;
∃ c,
  1 < c ∧
    c < 2 ∧
      (2 - c) * Real.exp c = 2 ∧
        ∃ rates,
          (∀ (n : ℕ),
              2 ≤ n →
                0 < rates n ∧
                  rates n < 1 ∧
                    1 < ↑n * rates n ∧
                      ↑n * rates n < 2 ∧ ∀ (p : ℝ), 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
            Filter.Tendsto (fun n => ↑n * rates n) Filter.atTop (nhds c) -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_finite_optima_scaled_tendsto



/-- info: ECRuntime.leadingOnes_fixedRate_source_precision : ∃ c,
  1 < c ∧
    c < 2 ∧
      (2 - c) * Real.exp c = 2 ∧
        (∀ (d : ℝ), 0 < d → ECRuntime.leadingOnesFixedRateCoefficient c ≤ ECRuntime.leadingOnesFixedRateCoefficient d) ∧
          round (10000 * c) = 15936 ∧ round (100000 * ECRuntime.leadingOnesFixedRateCoefficient c) = 77207 -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_source_precision


/-- info: ECRuntime.leadingOnes_fixedRate_finite_optimalCost_tendsto : have M := fun n p =>
  (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
    ∑ x,
      ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p ECRuntime.leadingOnesReal) (ECRuntime.leadingOnesTarget n)
        x;
∃ c,
  1 < c ∧
    c < 2 ∧
      (2 - c) * Real.exp c = 2 ∧
        ∃ rates,
          (∀ (n : ℕ),
              2 ≤ n →
                0 < rates n ∧
                  rates n < 1 ∧ M n (rates n) ≠ ⊤ ∧ ∀ (p : ℝ), 0 < p → p < 1 → p ≠ rates n → M n (rates n) < M n p) ∧
            Filter.Tendsto (fun n => ↑n * rates n) Filter.atTop (nhds c) ∧
              Filter.Tendsto (fun n => (M n (rates n)).toReal / ↑n ^ 2) Filter.atTop
                (nhds (ECRuntime.leadingOnesFixedRateCoefficient c)) -/
#guard_msgs in
#check @ECRuntime.leadingOnes_fixedRate_finite_optimalCost_tendsto


/-- info: ECRuntime.leadingOnes_uniform_formula_geometric : ∀ (n : ℕ) (p : ℝ),
  p ≠ 0 →
    1 - p ≠ 0 → ECRuntime.leadingOnesUniformExpectedRuntimeFormula n p = (1 - p) / (2 * p ^ 2) * ((1 - p)⁻¹ ^ n - 1) -/
#guard_msgs in
#check @ECRuntime.leadingOnes_uniform_formula_geometric


namespace ECRuntimeTest
open ECRuntime
open scoped BigOperators ENNReal

/-- The actual reciprocal schedule uses the previously excluded endpoint. -/
example : leadingOnesLocallyOptimalSchedule 0 = 1 := by
  norm_num [leadingOnesLocallyOptimalSchedule]

/-- Concrete dimension-two admissibility discharges all positive-hazard premises. -/
example :
    (∀ j : ℕ, j ≤ 2 → 0 ≤ leadingOnesLocallyOptimalSchedule j ∧
      leadingOnesLocallyOptimalSchedule j ≤ 1) ∧
    (∀ j : ℕ, j < 2 → 0 < leadingOnesLocallyOptimalSchedule j *
      (1 - leadingOnesLocallyOptimalSchedule j) ^ j) := by
  constructor
  · intro j _
    exact ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩
  · intro j _
    exact leadingOnesAdaptive_locallyOptimal_exitMass_pos j

/-- A genuinely nonterminal start reaches a positive boundary in finite mean. -/
example : runtimeSup
    (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
    (potentialTarget (leadingOnesBoundaryPotential (1 : Fin 2))) (allZeros 2) ≠ ⊤ := by
  apply leadingOnesAdaptive_boundaryRuntime_ne_top_of_pos_exitMass
    leadingOnesLocallyOptimalSchedule ?_ ?_ (1 : Fin 2) (allZeros 2)
  · intro j _
    exact ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩
  · intro j _
    exact leadingOnesAdaptive_locallyOptimal_exitMass_pos j

/-- Uniform dimension-one initialization gives actual mean one half. -/
example :
    ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
      (∑ x : BitString 1,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 1) x) = (1 / 2 : ENNReal) := by
  rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum]
  norm_num [Fin.sum_univ_succ]
  exact ENNReal_ofReal_half

/-- The empty problem needs no mutation iterations. -/
example :
    ((Fintype.card (BitString 0) : ENNReal)⁻¹) *
      (∑ x : BitString 0,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 0) x) = 0 := by
  rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum]
  simp

/-- The real-valued asymptotic statement cannot hide infinite means via toReal. -/
example (n : ℕ) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x) ≠ ⊤ := by
  rw [leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum]
  exact ENNReal.ofReal_ne_top

/-- A genuine interior competitor satisfies the global schedule comparison. -/
example :
    ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
      (∑ x : BitString 2,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 2) x) ≤
    ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
      (∑ x : BitString 2,
        runtimeSup (leadingOnesAdaptiveTransition (fun _ => (1 / 2 : ℝ)))
          (leadingOnesTarget 2) x) := by
  apply leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal
  intro j _
  norm_num

/-- The global result also applies to a competitor with zero exit hazards. -/
example :
    ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
      (∑ x : BitString 1,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 1) x) ≤
    ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
      (∑ x : BitString 1,
        runtimeSup (leadingOnesAdaptiveTransition (fun _ => (0 : ℝ)))
          (leadingOnesTarget 1) x) := by
  apply leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal
  intro j _
  norm_num

/-- The standard fixed scale has a strictly larger asymptotic coefficient. -/
example : Real.exp 1 / 4 < leadingOnesFixedRateCoefficient 1 :=
  leadingOnesAdaptive_optimalCoefficient_lt_fixedRate 1 (by norm_num)

/-- The comparison also applies to a fixed scale above one. -/
example : Real.exp 1 / 4 < leadingOnesFixedRateCoefficient 3 :=
  leadingOnesAdaptive_optimalCoefficient_lt_fixedRate 3 (by norm_num)

/-- Actual finite-dimensional means eventually separate at scale three,
at dimensions where the fixed mutation rate is admissible. -/
example : ∃ n : ℕ, 4 ≤ n ∧
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x) <
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (onePlusOneTransition (scaledMutationRate 3 n)
          (leadingOnesReal (n := n))) (leadingOnesTarget n) x) := by
  obtain ⟨n, hlt, hn⟩ :=
    ((leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale
      3 (by norm_num)).and (Filter.eventually_ge_atTop (4 : ℕ))).exists
  exact ⟨n, hn, hlt⟩

/-- The certified adaptive coefficient rounds to the source's `0.68`. -/
example : round (100 * (Real.exp 1 / 4)) = (68 : ℤ) :=
  leadingOnesAdaptive_optimalCoefficient_numerical_enclosure.2.2

/-- A genuine positive global minimizer realizes both reported fixed-rate
rounded values, rather than only satisfying a conditional root estimate. -/
example : ∃ c : ℝ, 0 < c ∧ round (100 * c) = (159 : ℤ) ∧
    round (100 * leadingOnesFixedRateCoefficient c) = (77 : ℤ) ∧
    ∀ d : ℝ, 0 < d → leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d := by
  obtain ⟨c, hlo, _hhi, _hroot, hmin, _hFlo, _hFhi, hrate, hcoef⟩ :=
    leadingOnes_fixedRate_optimum_numerical_enclosure
  exact ⟨c, lt_trans (by norm_num : (0 : ℝ) < 1593 / 1000) hlo, hrate, hcoef, hmin⟩

/-- A genuine optimal fixed scale contradicts a relative reduction above
sixteen percent against the exact standard fixed-scale coefficient. -/
example : ∃ c : ℝ, 0 < c ∧
    (∀ d : ℝ, 0 < d → leadingOnesFixedRateCoefficient c ≤ leadingOnesFixedRateCoefficient d) ∧
    (leadingOnesFixedRateCoefficient 1 - leadingOnesFixedRateCoefficient c) /
      leadingOnesFixedRateCoefficient 1 < (16 / 100 : ℝ) := by
  obtain ⟨c, hc, _hroot, hmin, _hlo, hhi⟩ :=
    leadingOnes_fixedRate_optimum_relativeImprovement_bounds
  exact ⟨c, hc, hmin, lt_trans hhi (by norm_num)⟩

/-- A positive dimension instantiates the finite adaptive enclosure. -/
example : ENNReal.ofReal (Real.exp 1 / 2) ≤
    ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
      (∑ x : BitString 2,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 2) x) ∧
    ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
      (∑ x : BitString 2,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget 2) x) ≤ ENNReal.ofReal (3 * Real.exp 1 / 2) := by
  have h := leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds 2
  constructor
  · calc
      ENNReal.ofReal (Real.exp 1 / 2) =
          ENNReal.ofReal (Real.exp 1 * ((2 : ℝ) ^ 2 - 2) / 4) :=
        congrArg ENNReal.ofReal (by ring)
      _ ≤ _ := h.1
  · calc
      _ ≤ ENNReal.ofReal (Real.exp 1 * ((2 : ℝ) ^ 2 + 2) / 4) := h.2
      _ = ENNReal.ofReal (3 * Real.exp 1 / 2) :=
        congrArg ENNReal.ofReal (by ring)

/-- A genuine positive fixed-scale minimizer realizes the further twelve-percent rounding. -/
example : ∃ c : ℝ, 0 < c ∧
    round (100 * ((leadingOnesFixedRateCoefficient c - Real.exp 1 / 4) /
      leadingOnesFixedRateCoefficient c)) = (12 : ℤ) := by
  obtain ⟨c, hc, _hmin, hr⟩ := leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve
  exact ⟨c, hc, hr⟩

/-- The rate-one score-zero endpoint still has actual later-level fiber half-entry. -/
example : ((Fintype.card {x : BitString 2 // leadingOnes x = 0} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 2 // leadingOnes x = 0}, ∑' t : ℕ,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
        (proposed_leadingOnesAdaptive_transition_stochastic leadingOnesLocallyOptimalSchedule
          (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
            (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)) x.val
        (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val (1 : Fin 2) t)) = 1 / 2 := by
  exact leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half leadingOnesLocallyOptimalSchedule
    (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 0 (1 : Fin 2) (by decide)

/-- A nonzero initial score and a free suffix exercise the restricted history involution. -/
example : ((Fintype.card {x : BitString 3 // leadingOnes x = 1} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 3 // leadingOnes x = 1}, ∑' t : ℕ,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 1 / 2))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 1 / 2)
          (by intro j _; constructor <;> norm_num)) x.val
        (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val (2 : Fin 3) t)) = 1 / 2 := by
  apply leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half (fun _ => 1 / 2)
    (by intro j _; constructor <;> norm_num) _ 1 (2 : Fin 3) (by decide)
  intro j _
  exact mul_pos (by norm_num) (pow_pos (by norm_num) _)

/-- Statewise crossing normalization includes a state already above the boundary. -/
example : (∑' t : ℕ, ENNReal.ofReal
    (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t)
      leadingOnesLocallyOptimalSchedule (1 : Fin 2) (allOnes 2))) = 1 :=
  adaptiveFirstCrossing_fixedInitial_tsum_one leadingOnesLocallyOptimalSchedule
    (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) (1 : Fin 2) (allOnes 2)

/-- Source T2 averages the two score-zero starts, with full current-level residence. -/
example : ((Fintype.card {x : BitString 2 // leadingOnes x = 0} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 2 // leadingOnes x = 0},
      runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule) (leadingOnesTarget 2) x.val) =
    ENNReal.ofReal (3 : ℝ) := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_eq (n := 2) leadingOnesLocallyOptimalSchedule
    (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 0 (by decide)
  exact h.trans (by norm_num [leadingOnesLocallyOptimalSchedule, Fin.sum_univ_succ])

/-- The last nonterminal level contributes its full mean, not a half mean. -/
example : ((Fintype.card {x : BitString 2 // leadingOnes x = 1} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 2 // leadingOnes x = 1},
      runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule) (leadingOnesTarget 2) x.val) =
    ENNReal.ofReal (4 : ℝ) := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_eq (n := 2) leadingOnesLocallyOptimalSchedule
    (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 1 (by decide)
  exact h.trans (by norm_num [leadingOnesLocallyOptimalSchedule, Fin.sum_univ_succ])

/-- The rate-one initial-level endpoint is included in source T2's corrected model. -/
example : ((Fintype.card {x : BitString 1 // leadingOnes x = 0} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 1 // leadingOnes x = 0},
      runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule) (leadingOnesTarget 1) x.val) =
    ENNReal.ofReal (1 : ℝ) := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_eq (n := 1) leadingOnesLocallyOptimalSchedule
    (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 0 (by decide)
  exact h.trans (by norm_num [leadingOnesLocallyOptimalSchedule, Fin.sum_univ_succ])

/-- An interior fixed rate and a free suffix give a nontrivial conditional mean. -/
example : ((Fintype.card {x : BitString 3 // leadingOnes x = 1} : ENNReal)⁻¹) *
    (∑ x : {x : BitString 3 // leadingOnes x = 1},
      runtimeSup (leadingOnesAdaptiveTransition (fun _ => 1 / 2)) (leadingOnesTarget 3) x.val) =
    ENNReal.ofReal (8 : ℝ) := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_eq (n := 3) (fun _ => 1 / 2)
    (by intro j _; constructor <;> norm_num)
    (fun j _ => mul_pos (by norm_num) (pow_pos (by norm_num) j)) 1 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- Time zero with two free suffix coordinates. -/
example : (4 : ENNReal) * ((Fintype.card (BitString 3) : ENNReal)⁻¹ *
    ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
        (proposed_leadingOnesAdaptive_transition_stochastic leadingOnesLocallyOptimalSchedule (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le, (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)) z
        {path : ℕ → BitString 3 | transitionTrajectoryState z path 0 = allZeros 3}) =
    (Fintype.card (BitString 3) : ENNReal)⁻¹ * ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
        (proposed_leadingOnesAdaptive_transition_stochastic leadingOnesLocallyOptimalSchedule (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le, (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩)) z
        {path : ℕ → BitString 3 | leadingOnes (transitionTrajectoryState z path 0) = 0} := by
  have h := leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint (n := 3)
    leadingOnesLocallyOptimalSchedule (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le, (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩) 0 0 (by decide) (allZeros 3) (leadingOnes_allZeros 3)
  have hc : Fintype.card {y : BitString 3 // leadingOnes y = 0} = 4 := by decide
  simpa only [hc, Nat.cast_ofNat] using h

/-- Interior mutation with a genuine two-coordinate joint suffix. -/
example : (4 : ENNReal) * ((Fintype.card (BitString 3) : ENNReal)⁻¹ *
    ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 1 / 2))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 1 / 2) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | transitionTrajectoryState z path 2 = allZeros 3}) =
    (Fintype.card (BitString 3) : ENNReal)⁻¹ * ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 1 / 2))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 1 / 2) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | leadingOnes (transitionTrajectoryState z path 2) = 0} := by
  have h := leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint (n := 3)
    (fun _ => 1 / 2) (by intro j _; constructor <;> norm_num) 2 0 (by decide) (allZeros 3) (leadingOnes_allZeros 3)
  have hc : Fintype.card {y : BitString 3 // leadingOnes y = 0} = 4 := by decide
  simpa only [hc, Nat.cast_ofNat] using h

/-- A trapped schedule requires no positive-hazard hypothesis. -/
example : (4 : ENNReal) * ((Fintype.card (BitString 3) : ENNReal)⁻¹ *
    ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 0))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 0) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | transitionTrajectoryState z path 2 = allZeros 3}) =
    (Fintype.card (BitString 3) : ENNReal)⁻¹ * ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 0))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 0) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | leadingOnes (transitionTrajectoryState z path 2) = 0} := by
  have h := leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint (n := 3)
    (fun _ => 0) (by intro j _; constructor <;> norm_num) 2 0 (by decide) (allZeros 3) (leadingOnes_allZeros 3)
  have hc : Fintype.card {y : BitString 3 // leadingOnes y = 0} = 4 := by decide
  simpa only [hc, Nat.cast_ofNat] using h

/-- The rate-one endpoint also permits a null score event. -/
example : (4 : ENNReal) * ((Fintype.card (BitString 3) : ENNReal)⁻¹ *
    ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 1))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 1) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | transitionTrajectoryState z path 1 = allZeros 3}) =
    (Fintype.card (BitString 3) : ENNReal)⁻¹ * ∑ z : BitString 3,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition (fun _ => 1))
        (proposed_leadingOnesAdaptive_transition_stochastic (fun _ => 1) (by intro j _; constructor <;> norm_num)) z
        {path : ℕ → BitString 3 | leadingOnes (transitionTrajectoryState z path 1) = 0} := by
  have h := leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint (n := 3)
    (fun _ => 1) (by intro j _; constructor <;> norm_num) 1 0 (by decide) (allZeros 3) (leadingOnes_allZeros 3)
  have hc : Fintype.card {y : BitString 3 // leadingOnes y = 0} = 4 := by decide
  simpa only [hc, Nat.cast_ofNat] using h

/-- Endpoint schedule, terminal mean and last nonterminal recurrence. -/
example : let T : ℕ → ENNReal := fun j =>
    (Fintype.card {x : BitString 1 // leadingOnes x = 1 - j} : ENNReal)⁻¹ *
      ∑ x : {x : BitString 1 // leadingOnes x = 1 - j},
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule) (leadingOnesTarget 1) x.val
  T 0 = 0 ∧ T 1 = ENNReal.ofReal (1 : ℝ) +
      ∑ j : Fin 1, (1 / 2 : ENNReal) ^ (1 - j.val) * T j.val := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_recurrence (n := 1)
    leadingOnesLocallyOptimalSchedule (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le, (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩) (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 1 (by decide) (by decide)
  convert h using 1; norm_num [leadingOnesLocallyOptimalSchedule]

/-- Actual distance-two recurrence under the optimal schedule. -/
example : let T : ℕ → ENNReal := fun j =>
    (Fintype.card {x : BitString 2 // leadingOnes x = 2 - j} : ENNReal)⁻¹ *
      ∑ x : {x : BitString 2 // leadingOnes x = 2 - j},
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule) (leadingOnesTarget 2) x.val
  T 0 = 0 ∧ T 2 = ENNReal.ofReal (1 : ℝ) +
      ∑ j : Fin 2, (1 / 2 : ENNReal) ^ (2 - j.val) * T j.val := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_recurrence (n := 2)
    leadingOnesLocallyOptimalSchedule (fun j _ => ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le, (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩) (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j) 2 (by decide) (by decide)
  convert h using 1; norm_num [leadingOnesLocallyOptimalSchedule]

/-- Interior schedule recurrence over multiple score fibers. -/
example : let T : ℕ → ENNReal := fun j =>
    (Fintype.card {x : BitString 3 // leadingOnes x = 3 - j} : ENNReal)⁻¹ *
      ∑ x : {x : BitString 3 // leadingOnes x = 3 - j},
        runtimeSup (leadingOnesAdaptiveTransition (fun _ => 1 / 2)) (leadingOnesTarget 3) x.val
  T 0 = 0 ∧ T 3 = ENNReal.ofReal (2 : ℝ) +
      ∑ j : Fin 3, (1 / 2 : ENNReal) ^ (3 - j.val) * T j.val := by
  have h := leadingOnesAdaptive_scoreFiber_runtime_recurrence (n := 3)
    (fun _ => 1 / 2) (by intro j _; constructor <;> norm_num) (fun j _ => mul_pos (by norm_num) (pow_pos (by norm_num) j)) 3 (by decide) (by decide)
  convert h using 1; norm_num

/-- The n1 finite objective is strictly decreasing at the interior witness. -/
example : deriv (leadingOnesUniformExpectedRuntimeFormula 1) (1 / 2) = -2 := by
  have h := (leadingOnes_fixedRate_finite_hasDerivAt 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num)).deriv
  norm_num at h
  exact h

/-- The n2 derivative also points toward its finite optimum above1/2. -/
example : deriv (leadingOnesUniformExpectedRuntimeFormula 2) (1 / 2) = -2 := by
  have h := (leadingOnes_fixedRate_finite_hasDerivAt 2 (by norm_num) (1 / 2) (by norm_num) (by norm_num)).deriv
  norm_num at h
  exact h

/-- The n3 finite derivative has changed sign by the same rate. -/
example : deriv (leadingOnesUniformExpectedRuntimeFormula 3) (1 / 2) = 6 := by
  have h := (leadingOnes_fixedRate_finite_hasDerivAt 3 (by norm_num) (1 / 2) (by norm_num) (by norm_num)).deriv
  norm_num at h
  exact h

/-- The dimension-two stationary rate is the expected finite root, not c*/n. -/
example : 0 < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < 1 ∧
    1 < 2 * (2 - Real.sqrt 2) ∧ 2 * (2 - Real.sqrt 2) < 2 ∧
    deriv (leadingOnesUniformExpectedRuntimeFormula 2) (2 - Real.sqrt 2) = 0 := by
  obtain ⟨p, hp0, hp1, hlo, hhi, hz, hd⟩ := leadingOnes_fixedRate_finite_stationary_exists 2 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hlo hhi hz
  have hfactor : 3 * p - 2 + (2 - p) * (1 - p) ^ 2 = -p * (p ^ 2 - 4 * p + 2) := by ring
  rw [hfactor, mul_eq_zero] at hz
  have hquad : p ^ 2 - 4 * p + 2 = 0 := hz.resolve_left (neg_ne_zero.mpr hp0.ne')
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsp := Real.sqrt_nonneg (2 : ℝ)
  have hsplit : (p - 2 + Real.sqrt 2) * (p - 2 - Real.sqrt 2) = 0 := by nlinarith
  have heq : p = 2 - Real.sqrt 2 := by
    rcases mul_eq_zero.mp hsplit with h | h
    · linarith
    · linarith
  simpa only [heq] using And.intro hp0 (And.intro hp1 (And.intro hlo (And.intro hhi hd)))

/-- The finite dimension-three root is strictly inside its source bracket. -/
example : ∃ p : ℝ, 1 / 3 < p ∧ p < 2 / 3 ∧
    deriv (leadingOnesUniformExpectedRuntimeFormula 3) p = 0 := by
  obtain ⟨p, _hp0, _hp1, hlo, hhi, _hz, hd⟩ := leadingOnes_fixedRate_finite_stationary_exists 3 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hlo hhi
  exact ⟨p, by linarith, by linarith, hd⟩

/-- Dimension one has no interior stationary rate, matching the source exception. -/
example : ¬ ∃ p : ℝ, 0 < p ∧ p < 1 ∧ deriv (leadingOnesUniformExpectedRuntimeFormula 1) p = 0 := by
  rintro ⟨p, hp0, hp1, hz⟩
  have h := (leadingOnes_fixedRate_finite_hasDerivAt 1 (by norm_num) p hp0 hp1).deriv
  rw [hz] at h
  norm_num only [Nat.cast_one, one_add_one_eq_two, pow_one] at h
  have hnum : 2 * p - 2 + (2 - p) * (1 - p) = -p * (1 - p) := by ring
  rw [hnum] at h
  have hqp : 0 < 1 - p := by linarith
  have hneg : -p * (1 - p) / (2 * p ^ 3 * (1 - p)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
  linarith


/-- The actual finite optimum in dimension two strictly beats standard rate1/2. -/
example : ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
    (Fintype.card (BitString 2) : ENNReal)⁻¹ *
      (∑ x : BitString 2, runtimeSup (onePlusOneTransition r (leadingOnesReal (n := 2)))
        (leadingOnesTarget 2) x) <
    (Fintype.card (BitString 2) : ENNReal)⁻¹ *
      (∑ x : BitString 2, runtimeSup (onePlusOneTransition (1 / 2) (leadingOnesReal (n := 2)))
        (leadingOnesTarget 2) x) := by
  obtain ⟨r, hr0, hr1, hlo, _hhi, hmin⟩ := leadingOnes_fixedRate_finite_unique_minimum 2 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hlo
  exact ⟨r, by linarith, hr1, hmin (1 / 2) (by norm_num) (by norm_num) (by linarith)⟩

/-- The unique actual minimum is strict on both sides of the n3 bracket. -/
example : ∃ r : ℝ, 1 / 3 < r ∧ r < 2 / 3 ∧
    let M : ℝ → ENNReal := fun p => (Fintype.card (BitString 3) : ENNReal)⁻¹ *
      ∑ x : BitString 3, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := 3)))
        (leadingOnesTarget 3) x
    M r < M (1 / 3) ∧ M r < M (2 / 3) := by
  obtain ⟨r, _hr0, _hr1, hlo, hhi, hmin⟩ := leadingOnes_fixedRate_finite_unique_minimum 3 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hlo hhi
  exact ⟨r, by linarith, by linarith,
    hmin (1 / 3) (by norm_num) (by norm_num) (by linarith),
    hmin (2 / 3) (by norm_num) (by norm_num) (by linarith)⟩


/-- The same finite optimizers eventually enter the certified numerical root band. -/
example : ∃ rates : ℕ → ℝ, 0 < rates 2 ∧ rates 2 < 1 ∧
    ∀ᶠ n : ℕ in Filter.atTop, (1593 / 1000 : ℝ) < (n : ℝ) * rates n ∧
      (n : ℝ) * rates n < (797 / 500 : ℝ) := by
  obtain ⟨c, hc1, _hc2, hroot, rates, hminimum, hlimit⟩ :=
    leadingOnes_fixedRate_finite_optima_scaled_tendsto
  obtain ⟨d, hdlo, hdhi, hdroot, _, _, _, _, _⟩ :=
    leadingOnes_fixedRate_optimum_numerical_enclosure
  have hd1 : 1 < d := lt_trans (by norm_num) hdlo
  have hcd : c = d := proposed_leadingOnes_stationaryFactor_strictAntiOn.injOn
    (show c ∈ Set.Ioi 1 from hc1) (show d ∈ Set.Ioi 1 from hd1) (hroot.trans hdroot.symm)
  have hclo : (1593 / 1000 : ℝ) < c := by simpa only [hcd] using hdlo
  have hchi : c < (797 / 500 : ℝ) := by simpa only [hcd] using hdhi
  have hlo := (tendsto_const_nhds : Filter.Tendsto (fun _n : ℕ => (1593 / 1000 : ℝ))
    Filter.atTop (nhds (1593 / 1000 : ℝ))).eventually_lt hlimit hclo
  have hhi := hlimit.eventually_lt (tendsto_const_nhds :
    Filter.Tendsto (fun _n : ℕ => (797 / 500 : ℝ)) Filter.atTop (nhds (797 / 500 : ℝ))) hchi
  exact ⟨rates, (hminimum 2 (by norm_num)).1, (hminimum 2 (by norm_num)).2.1, hlo.and hhi⟩

/-- Actual finite optimal rates vanish, while remaining admissible in every n>=2. -/
example : ∃ rates : ℕ → ℝ, Filter.Tendsto rates Filter.atTop (nhds (0 : ℝ)) ∧
    ∀ n : ℕ, 2 ≤ n → 0 < rates n ∧ rates n < 1 := by
  obtain ⟨c, _hc1, _hc2, _hroot, rates, hminimum, hlimit⟩ :=
    leadingOnes_fixedRate_finite_optima_scaled_tendsto
  have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  have hproduct : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * rates n) * (n : ℝ)⁻¹)
      Filter.atTop (nhds (0 : ℝ)) := by simpa only [mul_zero] using hlimit.mul hinv
  have hrates : Filter.Tendsto rates Filter.atTop (nhds (0 : ℝ)) := by
    apply hproduct.congr'
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hN]
  exact ⟨rates, hrates, fun n hn => ⟨(hminimum n hn).1, (hminimum n hn).2.1⟩⟩


/-- The printed coefficient is not the certified nearest-five-decimal rounding. -/
example : ∃ c : ℝ, 1 < c ∧ (2 - c) * Real.exp c = 2 ∧
    round (100000 * leadingOnesFixedRateCoefficient c) ≠ (77201 : ℤ) := by
  obtain ⟨c, hc1, _hc2, hroot, _hmin, _hrate, hcost⟩ := leadingOnes_fixedRate_source_precision
  refine ⟨c, hc1, hroot, ?_⟩
  rw [hcost]
  norm_num

/-- The reused exact geometric formula has a genuine nonzero finite witness. -/
example : leadingOnesUniformExpectedRuntimeFormula 2 (1 / 2) = 3 := by
  have h := leadingOnes_uniform_formula_geometric 2 (1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Actual finite optimal means are finite and eventually in the source coefficient band. -/
example : let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
    ∃ rates : ℕ → ℝ, (∀ n : ℕ, 2 ≤ n → M n (rates n) ≠ ⊤) ∧
      ∀ᶠ n : ℕ in Filter.atTop, (77 / 100 : ℝ) < (M n (rates n)).toReal / (n : ℝ) ^ 2 ∧
        (M n (rates n)).toReal / (n : ℝ) ^ 2 < (78 / 100 : ℝ) := by
  obtain ⟨c, hc1, _hc2, hroot, rates, hminimum, _hscale, hcost⟩ :=
    leadingOnes_fixedRate_finite_optimalCost_tendsto
  obtain ⟨d, hdlo, _hdhi, hdroot, _hdmin, hFlo, hFhi, _hr, _hf⟩ :=
    leadingOnes_fixedRate_optimum_numerical_enclosure
  have hd1 : 1 < d := lt_trans (by norm_num) hdlo
  have hcd : c = d := proposed_leadingOnes_stationaryFactor_strictAntiOn.injOn
    (show c ∈ Set.Ioi 1 from hc1) (show d ∈ Set.Ioi 1 from hd1) (hroot.trans hdroot.symm)
  have hLower : (77 / 100 : ℝ) < leadingOnesFixedRateCoefficient c := by rw [hcd]; linarith only [hFlo]
  have hUpper : leadingOnesFixedRateCoefficient c < (78 / 100 : ℝ) := by rw [hcd]; linarith only [hFhi]
  have hlo := (tendsto_const_nhds : Filter.Tendsto (fun _n : ℕ => (77 / 100 : ℝ))
    Filter.atTop (nhds (77 / 100 : ℝ))).eventually_lt hcost hLower
  have hhi := hcost.eventually_lt (tendsto_const_nhds : Filter.Tendsto (fun _n : ℕ => (78 / 100 : ℝ))
    Filter.atTop (nhds (78 / 100 : ℝ))) hUpper
  exact ⟨rates, fun n hn => (hminimum n hn).2.2.1, hlo.and hhi⟩

/-- Corrected source precision belongs to the SAME actual optimal rate and cost limits. -/
example : let M : ℕ → ℝ → ENNReal := fun n p => (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p (leadingOnesReal (n := n))) (leadingOnesTarget n) x
    ∃ c : ℝ, ∃ rates : ℕ → ℝ, round (10000 * c) = (15936 : ℤ) ∧
      round (100000 * leadingOnesFixedRateCoefficient c) = (77207 : ℤ) ∧
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * rates n) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ => (M n (rates n)).toReal / (n : ℝ) ^ 2)
        Filter.atTop (nhds (leadingOnesFixedRateCoefficient c)) := by
  obtain ⟨c, hc1, _hc2, hroot, rates, _hminimum, hscale, hcost⟩ :=
    leadingOnes_fixedRate_finite_optimalCost_tendsto
  obtain ⟨d, hd1, _hd2, hdroot, _hdmin, hr, hf⟩ := leadingOnes_fixedRate_source_precision
  have hcd : c = d := proposed_leadingOnes_stationaryFactor_strictAntiOn.injOn
    (show c ∈ Set.Ioi 1 from hc1) (show d ∈ Set.Ioi 1 from hd1) (hroot.trans hdroot.symm)
  have hr' : round (10000 * c) = (15936 : ℤ) := by simpa only [hcd] using hr
  have hf' : round (100000 * leadingOnesFixedRateCoefficient c) = (77207 : ℤ) := by simpa only [hcd] using hf
  exact ⟨c, rates, hr', hf', hscale, hcost⟩

end ECRuntimeTest
