import ECRuntimeTest.P07AxiomAudit
import ECRuntime.FitnessLevelHistory
import ECRuntime.GraphConnectivityMutation
import ECRuntime.GenericDriftLowerFiniteHorizonResearch
import ECRuntime.MuPlusOnePopulation
import ECRuntime.OneMaxSourceRuntimeLower
import ECRuntime.OneMaxSourceInitialization
import ECRuntime.OneMaxSourceCappedDrift
import ECRuntime.OneMaxSourceHarmonicExcess
import ECRuntime.OneMaxIndependentBitHarmonicDrift
import ECRuntime.IndependentBitMaskShell
import ECRuntime.LeadingOnesOperatorClosedForms
import ECRuntime.FastBitMutation
import ECRuntime.ShiftedBitMutation
import ECRuntime.ResamplingBitMutation
import ECRuntime.LeadingOnesUnaryOccupation
import ECRuntime.LeadingOnesUnaryEntryResidence
import ECRuntime.OneMaxUnaryAllDimensionSharpUniformTarget
import ECRuntime.OneMaxUnaryFixedTargetHarmonic
import ECRuntime.BinomialHarmonicTargetCorrection
import ECRuntime.OneMaxUnaryUniformFixedTarget
import ECRuntime.OneMaxUnarySharpUniformTarget
import ECRuntime.StaticUnaryUnbiasedMomentFamilies

/-! Generated type and axiom pins from the pinned compiler. Do not edit expected
messages to accommodate statement changes. Concrete witnesses follow the pins. -/

/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_progress_mass_lower_bound : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < n →
    ∀ (x : ECRuntime.BitString n),
      ↑(ECRuntime.oneMaxPotential x) * (law.oneBitMass / ↑n) ≤
        ECRuntime.finiteEventMass law.weight fun mask =>
          ECRuntime.oneMaxPotential (ECRuntime.selectedAfterMask ECRuntime.oneMaxReal x mask) <
            ECRuntime.oneMaxPotential x
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_progress_mass_lower_bound


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < n →
    0 < law.oneBitMass →
      ∀ (r : ℕ) (x : ECRuntime.BitString n),
        r ≤ ECRuntime.oneMaxPotential x →
          ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) (ECRuntime.oneMaxEAZeroAtMost r) x ≤
            ENNReal.ofReal
              (↑n / law.oneBitMass * (ECRuntime.harmonicReal (ECRuntime.oneMaxPotential x) - ECRuntime.harmonicReal r))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < n →
    0 < law.oneBitMass →
      ∀ k ≤ n,
        ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) {x | k ≤ ECRuntime.oneMax x} (ECRuntime.allZeros n) ≤
          ENNReal.ofReal (↑n / law.oneBitMass * (ECRuntime.harmonicReal n - ECRuntime.harmonicReal (n - k)))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic


/-- info: ECRuntime.binomialHarmonicUpperTargetCorrection : ℕ → ℕ → ℝ
-/
#guard_msgs in
#check @ECRuntime.binomialHarmonicUpperTargetCorrection


/-- info: ECRuntime.binomialHarmonicUpperTargetCorrection_bounds : ∀ (n k : ℕ),
  0 < n →
    ↑n / 2 ≤ ↑k →
      0 ≤ ECRuntime.binomialHarmonicUpperTargetCorrection n k ∧
        ECRuntime.binomialHarmonicUpperTargetCorrection n k ≤
          ECRuntime.harmonicReal n * Real.exp (-2 * (↑k - ↑n / 2) ^ 2 / ↑n)
-/
#guard_msgs in
#check @ECRuntime.binomialHarmonicUpperTargetCorrection_bounds


/-- info: ECRuntime.stage260_sum_by_zeroCount : ∀ (n : ℕ) (f : ℕ → ℝ),
  ∑ x, f (ECRuntime.zeroCount x) = ∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * f k
-/
#guard_msgs in
#check @ECRuntime.stage260_sum_by_zeroCount


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_runtimeMean_le : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < n →
    0 < law.oneBitMass →
      ∀ k ≤ n,
        (2 ^ n)⁻¹ * ∑ x, ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) {y | k ≤ ECRuntime.oneMax y} x ≤
          ENNReal.ofReal
            (↑n / law.oneBitMass *
              ((∑ d ∈ Finset.range (n + 1), ↑(n.choose d) * ECRuntime.harmonicReal d) / 2 ^ n -
                  ECRuntime.harmonicReal (n - k) +
                ECRuntime.binomialHarmonicUpperTargetCorrection n k))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_runtimeMean_le


/-- info: ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_bound : ∀ (n k : ℕ),
  0 < n →
    ↑n / 2 + 2 * √(↑n * Real.log ↑n) ≤ ↑k →
      0 ≤ ↑n * ECRuntime.binomialHarmonicUpperTargetCorrection n k ∧
        ↑n * ECRuntime.binomialHarmonicUpperTargetCorrection n k ≤ 1 / ↑n ^ 6
-/
#guard_msgs in
#check @ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_bound


/-- info: ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero : ∀ (k : ℕ → ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, ↑n / 2 + 2 * √(↑n * Real.log ↑n) ≤ ↑(k n)) →
    Filter.Tendsto (fun n => ↑n * ECRuntime.binomialHarmonicUpperTargetCorrection n (k n)) Filter.atTop (nhds 0)
-/
#guard_msgs in
#check @ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero


/-- info: ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_even_eventual_upper : ∀ (eps : ℝ),
  0 < eps →
    ∃ M,
      ∀ (m : ℕ),
        M ≤ m →
          ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation (2 * m)),
            0 < law.oneBitMass →
              ∀ k ≤ 2 * m,
                ↑(2 * m) / 2 + 2 * √(↑(2 * m) * Real.log ↑(2 * m)) ≤ ↑k →
                  (2 ^ (2 * m))⁻¹ *
                      ∑ x, ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) {y | k ≤ ECRuntime.oneMax y} x ≤
                    ENNReal.ofReal
                      (↑(2 * m) / law.oneBitMass *
                        (ECRuntime.harmonicReal m - ECRuntime.harmonicReal (2 * m - k) - (1 / 2 - eps) / ↑(2 * m)))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_even_eventual_upper


/-- info: ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper : ∀ (eps : ℝ),
  0 < eps →
    ∃ N,
      ∀ (n : ℕ),
        N ≤ n →
          ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation n),
            0 < law.oneBitMass →
              ∀ k ≤ n,
                ↑n / 2 + 2 * √(↑n * Real.log ↑n) ≤ ↑k →
                  (2 ^ n)⁻¹ *
                      ∑ x, ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) {y | k ≤ ECRuntime.oneMax y} x ≤
                    ENNReal.ofReal
                      (↑n / law.oneBitMass *
                        ((ECRuntime.harmonicReal (n / 2) + ECRuntime.harmonicReal ((n + 1) / 2)) / 2 -
                            ECRuntime.harmonicReal (n - k) -
                          (1 / 2 - eps) / ↑n))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper


/-- info: ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper : ∀
  (eps : ℝ),
  0 < eps →
    ∃ N,
      ∀ (n : ℕ),
        N ≤ n →
          ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation n),
            0 < law.oneBitMass →
              ∀ k ≤ n,
                ↑n / 2 + 2 * √(↑n * Real.log ↑n) ≤ ↑k →
                  1 +
                      (2 ^ n)⁻¹ *
                        ∑ x, ECRuntime.runtimeSup (law.transition ECRuntime.oneMaxReal) {y | k ≤ ECRuntime.oneMax y} x ≤
                    1 +
                      ENNReal.ofReal
                        (↑n / law.oneBitMass *
                          ((ECRuntime.harmonicReal (n / 2) + ECRuntime.harmonicReal ((n + 1) / 2)) / 2 -
                              ECRuntime.harmonicReal (n - k) -
                            (1 / 2 - eps) / ↑n))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformFirstCrossing_exact_eq_skip : ∀ {n t : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n) (i : Fin n),
  ((↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ h,
        if ECRuntime.leadingOnesFirstCrossingExact i h then
          ECRuntime.finiteTrajectoryWeight (law.transition ECRuntime.leadingOnesReal) t h.1 h.2
        else 0) =
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
      ∑ h,
        if ECRuntime.leadingOnesFirstCrossingSkip i h then
          ECRuntime.finiteTrajectoryWeight (law.transition ECRuntime.leadingOnesReal) t h.1 h.2
        else 0
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformFirstCrossing_exact_eq_skip


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevel_exitMass_eq : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n) (x : ECRuntime.BitString n) (i : Fin n),
  ECRuntime.leadingOnes x = ↑i →
    (ECRuntime.finiteEventMass (law.transition ECRuntime.leadingOnesReal x) fun y => ECRuntime.leadingOnes y ≠ ↑i) =
      law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevel_exitMass_eq


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_finiteLevelSurvival_eq_pow : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n) (i : Fin n) (k : ℕ) (x : ECRuntime.BitString n),
  ECRuntime.leadingOnes x = ↑i →
    ECRuntime.finiteLevelSurvival (law.transition ECRuntime.leadingOnesReal) {y | ECRuntime.leadingOnes y = ↑i} k x =
      (1 - law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i)) ^ k
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_finiteLevelSurvival_eq_pow


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_boundary_runtimeSup_ne_top : ∀ {n : ℕ}
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < law.oneBitMass →
    ∀ (i : Fin n) (x : ECRuntime.BitString n),
      ECRuntime.runtimeSup (law.transition ECRuntime.leadingOnesReal)
          (ECRuntime.potentialTarget (ECRuntime.leadingOnesBoundaryPotential i)) x ≠
        ⊤
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_boundary_runtimeSup_ne_top


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformEventualExactEntry_eq_half : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)]
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < law.oneBitMass →
    ∀ (i : Fin n),
      ∑' (t : ℕ),
          ENNReal.ofReal
            ((↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
              ∑ h,
                if ECRuntime.leadingOnesFirstCrossingExact i h then
                  ECRuntime.finiteTrajectoryWeight (law.transition ECRuntime.leadingOnesReal) t h.1 h.2
                else 0) =
        ENNReal.ofReal (1 / 2)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformEventualExactEntry_eq_half


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (law : ECRuntime.StaticUnaryUnbiasedMutation n) (x : ECRuntime.BitString n) (i : Fin n) (t : ℕ),
  (ECRuntime.transitionTrajectoryMeasure (law.transition ECRuntime.leadingOnesReal) ⋯ x)
      (ECRuntime.leadingOnesScoreLevelAtTimeSet x i t) =
    ∑ s ∈ Finset.range (t + 1),
      (ECRuntime.transitionTrajectoryMeasure (law.transition ECRuntime.leadingOnesReal) ⋯ x)
          (ECRuntime.leadingOnesTrajectoryFirstCrossingExactSet i x s) *
        ENNReal.ofReal (1 - law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i)) ^ (t - s)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < law.oneBitMass →
    ∀ (x : ECRuntime.BitString n) (i : Fin n),
      ∑' (t : ℕ),
          (ECRuntime.transitionTrajectoryMeasure (law.transition ECRuntime.leadingOnesReal) ⋯ x)
            (ECRuntime.leadingOnesScoreLevelAtTimeSet x i t) =
        (∑' (s : ℕ),
            (ECRuntime.transitionTrajectoryMeasure (law.transition ECRuntime.leadingOnesReal) ⋯ x)
              (ECRuntime.leadingOnesTrajectoryFirstCrossingExactSet i x s)) *
          ENNReal.ofReal (law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i))⁻¹
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformExactLevelOccupationTotal_eq : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [inst_1 : MeasurableSingletonClass (ECRuntime.BitString n)]
  (law : ECRuntime.StaticUnaryUnbiasedMutation n),
  0 < law.oneBitMass →
    ∀ (i : Fin n),
      (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
          ∑ x,
            ∑' (t : ℕ),
              (ECRuntime.transitionTrajectoryMeasure (law.transition ECRuntime.leadingOnesReal) ⋯ x)
                (ECRuntime.leadingOnesScoreLevelAtTimeSet x i t) =
        ENNReal.ofReal (1 / (2 * law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i)))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformExactLevelOccupationTotal_eq


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_unary_uniformFixedTarget_runtimeMean_eq : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)]
  (law : ECRuntime.StaticUnaryUnbiasedMutation n) (k : ℕ) (hk : k ≤ n),
  k = 0 ∨ 0 < law.oneBitMass →
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x, ECRuntime.runtimeSup (law.transition ECRuntime.leadingOnesReal) {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal
        (∑ i, 1 / (2 * law.maskEventMass (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent (Fin.castLE hk i))))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_unary_uniformFixedTarget_runtimeMean_eq


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw : {n : ℕ} →
  0 < n → (p : ℝ) → 0 < p → p < 1 → ECRuntime.StaticUnaryUnbiasedMutation n
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_oneBitMass : ∀ {n : ℕ} (hn : 0 < n) (p : ℝ) (hp0 : 0 < p)
  (hp1 : p < 1),
  (ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw hn p hp0 hp1).oneBitMass =
    ↑n * (p * (1 - p) ^ (n - 1)) / (1 - (1 - p) ^ n)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_oneBitMass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_lowestMaskEvent_mass : ∀ {n : ℕ} (hn : 0 < n) (p : ℝ)
  (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n),
  (ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw hn p hp0 hp1).maskEventMass
      (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i) =
    p * (1 - p) ^ ↑i / (1 - (1 - p) ^ n)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_lowestMaskEvent_mass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (hn : 0 < n)
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
  ∀ k ≤ n,
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup
            ((ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw hn p hp0 hp1).transition ECRuntime.leadingOnesReal)
            {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal (∑ i, (1 - (1 - p) ^ n) / (2 * p * (1 - p) ^ ↑i))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw : {n : ℕ} →
  0 < n → (p : ℝ) → 0 < p → p < 1 → ECRuntime.StaticUnaryUnbiasedMutation n
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_oneBitMass : ∀ {n : ℕ} (hn : 0 < n) (p : ℝ) (hp0 : 0 < p)
  (hp1 : p < 1),
  (ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw hn p hp0 hp1).oneBitMass =
    ↑n * (p * (1 - p) ^ (n - 1)) + (1 - p) ^ n
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_oneBitMass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_lowestMaskEvent_mass : ∀ {n : ℕ} (hn : 0 < n) (p : ℝ) (hp0 : 0 < p)
  (hp1 : p < 1) (i : Fin n),
  (ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw hn p hp0 hp1).maskEventMass
      (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i) =
    p * (1 - p) ^ ↑i + (1 - p) ^ n / ↑n
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_lowestMaskEvent_mass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_uniformFixedTarget_runtimeMean_eq : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (hn : 0 < n)
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
  ∀ k ≤ n,
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup
            ((ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw hn p hp0 hp1).transition ECRuntime.leadingOnesReal)
            {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal (∑ i, 1 / (2 * (p * (1 - p) ^ ↑i + (1 - p) ^ n / ↑n)))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_uniformFixedTarget_runtimeMean_eq


/-- info: ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer : ℕ → ℝ → ℝ
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw : {n : ℕ} → 2 ≤ n → ℝ → ECRuntime.StaticUnaryUnbiasedMutation n
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_oneBitMass_pos : ∀ {n : ℕ} (hn : 2 ≤ n) (β : ℝ),
  0 < (ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw hn β).oneBitMass
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_oneBitMass_pos


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_lowestMaskEvent_mass : ∀ {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (i : Fin n),
  (ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw hn β).maskEventMass
      (ECRuntime.StaticUnaryUnbiasedMutation.lowestMaskEvent i) =
    (∑ a ∈ Finset.Icc 1 (n / 2), ↑a ^ (-β) * (↑a / ↑n) * (1 - ↑a / ↑n) ^ ↑i) /
      ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer n β
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_lowestMaskEvent_mass


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_uniformFixedTarget_runtimeMean_eq : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (hn : 2 ≤ n)
  (β : ℝ),
  ∀ k ≤ n,
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup
            ((ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw hn β).transition ECRuntime.leadingOnesReal)
            {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal
        (∑ i,
          ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer n β /
            (2 * ∑ a ∈ Finset.Icc 1 (n / 2), ↑a ^ (-β) * (↑a / ↑n) * (1 - ↑a / ↑n) ^ ↑i))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_uniformFixedTarget_runtimeMean_eq


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (hn : 0 < n),
  ∀ k ≤ n,
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup
            ((ECRuntime.StaticUnaryUnbiasedMutation.uniformOneBitLaw hn).transition ECRuntime.leadingOnesReal)
            {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal (↑k * ↑n / 2)
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (p : ℝ),
  0 < p →
    p < 1 →
      ∀ k ≤ n,
        (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
            ∑ x,
              ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p ECRuntime.leadingOnesReal)
                {y | k ≤ ECRuntime.leadingOnes y} x =
          ENNReal.ofReal (((1 - p) ^ (1 - ↑k) - (1 - p)) / (2 * p ^ 2))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm


/-- info: @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm : ∀ {n : ℕ}
  [inst : MeasurableSpace (ECRuntime.BitString n)] [MeasurableSingletonClass (ECRuntime.BitString n)] (hn : 0 < n)
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
  ∀ k ≤ n,
    (↑(Fintype.card (ECRuntime.BitString n)))⁻¹ *
        ∑ x,
          ECRuntime.runtimeSup
            ((ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw hn p hp0 hp1).transition ECRuntime.leadingOnesReal)
            {y | k ≤ ECRuntime.leadingOnes y} x =
      ENNReal.ofReal (((1 - p) ^ (1 - ↑k) - (1 - p)) / (2 * p ^ 2) * (1 - (1 - p) ^ n))
-/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm


/-- info: @ECRuntime.independentBitMask_jointCard_sum : ∀ {n : ℕ} (p : ℝ) (S : ECRuntime.MutationMask n) (f : ℕ → ℕ → ℝ),
  ∑ M, ECRuntime.mutationMaskWeight p M * f (Finset.card (S ∩ M)) (Finset.card (Sᶜ ∩ M)) =
    ∑ u ∈ Finset.range (Finset.card S + 1),
      ∑ v ∈ Finset.range (Finset.card Sᶜ + 1),
        ↑((Finset.card S).choose u) * ↑((Finset.card Sᶜ).choose v) * p ^ u * (1 - p) ^ (Finset.card S - u) * p ^ v *
            (1 - p) ^ (Finset.card Sᶜ - v) *
          f u v
-/
#guard_msgs in
#check @ECRuntime.independentBitMask_jointCard_sum


/-- info: @ECRuntime.oneCoordinateSet : {n : ℕ} → ECRuntime.BitString n → ECRuntime.MutationMask n
-/
#guard_msgs in
#check @ECRuntime.oneCoordinateSet


/-- info: @ECRuntime.oneCoordinateSet_card : ∀ {n : ℕ} (x : ECRuntime.BitString n),
  Finset.card (ECRuntime.oneCoordinateSet x) = ECRuntime.oneCount x
-/
#guard_msgs in
#check @ECRuntime.oneCoordinateSet_card


/-- info: @ECRuntime.minOneMax_maskProgress_eq_subsetLoss : ∀ {n : ℕ} (x : ECRuntime.BitString n) (M : ECRuntime.MutationMask n),
  ↑(ECRuntime.oneCount x) -
      ↑(ECRuntime.oneCount (ECRuntime.selectedAfterMask (fun z => -↑(ECRuntime.oneCount z)) x M)) =
    ↑(Finset.card (ECRuntime.oneCoordinateSet x ∩ M) - Finset.card ((ECRuntime.oneCoordinateSet x)ᶜ ∩ M))
-/
#guard_msgs in
#check @ECRuntime.minOneMax_maskProgress_eq_subsetLoss


/-- info: @ECRuntime.minOneMax_expectedHarmonicProgress_le : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p < 1 →
      ∀ (x : ECRuntime.BitString n),
        0 ≤
            ∑ y,
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                (ECRuntime.harmonicReal (ECRuntime.oneCount x) - ECRuntime.harmonicReal (ECRuntime.oneCount y)) ∧
          ∑ y,
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                (ECRuntime.harmonicReal (ECRuntime.oneCount x) - ECRuntime.harmonicReal (ECRuntime.oneCount y)) ≤
            p * (1 - p) ^ (n - 1) *
              (1 + p / (1 - p) + ↑(n - ECRuntime.oneCount x) * (p / (1 - p)) ^ 2) ^ ECRuntime.oneCount x
-/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedHarmonicProgress_le


/-- info: @ECRuntime.minOneMax_source_harmonicDrift_le : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p < 1 →
      0 < Real.log ↑n →
        18 / (5 * (1 - p) ^ 2 * Real.log ↑n) < 1 →
          ∀ (x : ECRuntime.BitString n),
            ECRuntime.oneCount x ≤ n - ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊ →
              ∑ y,
                  ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                    (ECRuntime.harmonicReal (ECRuntime.oneCount x) - ECRuntime.harmonicReal (ECRuntime.oneCount y)) ≤
                p * (1 - p) ^ (n - 1) * (1 + 18 / (5 * (1 - p) ^ 2 * Real.log ↑n)) -/
#guard_msgs in
#check @ECRuntime.minOneMax_source_harmonicDrift_le



/-- info: @ECRuntime.finiteCount_expectation_mono_of_cdf : ∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β]
  (wa : α → ℝ) (wb : β → ℝ) (fa : α → ℕ) (fb : β → ℕ) (N : ℕ),
  ∑ x, wa x = 1 →
    ∑ y, wb y = 1 →
      (∀ (x : α), fa x ≤ N) →
        (∀ (y : β), fb y ≤ N) →
          (∀ (j : ℕ),
              (ECRuntime.finiteEventMass wb fun y => fb y ≤ j) ≤ ECRuntime.finiteEventMass wa fun x => fa x ≤ j) →
            ∀ (V : ℕ → ℝ), Monotone V → ∑ x, wa x * V (fa x) ≤ ∑ y, wb y * V (fb y) -/
#guard_msgs in
#check @ECRuntime.finiteCount_expectation_mono_of_cdf


/-- info: @ECRuntime.minOneMax_source_cappedHarmonicDrift_le : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p ≤ 1 / 2 →
      0 < Real.log ↑n →
        18 / (5 * (1 - p) ^ 2 * Real.log ↑n) < 1 →
          ∀ r ≤ n - ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊,
            ∀ (x : ECRuntime.BitString n),
              have a := n - ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊;
              ∑ y,
                  ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                    (ECRuntime.harmonicReal (min (ECRuntime.oneCount x) a) -
                        ECRuntime.harmonicReal (min (ECRuntime.oneCount x) r) -
                      (ECRuntime.harmonicReal (min (ECRuntime.oneCount y) a) -
                        ECRuntime.harmonicReal (min (ECRuntime.oneCount y) r))) ≤
                p * (1 - p) ^ (n - 1) * (1 + 18 / (5 * (1 - p) ^ 2 * Real.log ↑n)) -/
#guard_msgs in
#check @ECRuntime.minOneMax_source_cappedHarmonicDrift_le


/-- info: @ECRuntime.uniformBitString_sourceResidual_badMass_le : ∀ {n : ℕ} {p : ℝ},
  0 < p →
    p < 1 →
      0 < Real.log ↑n →
        18 / (5 * (1 - p) ^ 2 * Real.log ↑n) < 1 →
          have a := n - ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊;
          (∑ x, if ECRuntime.oneCount x < a then 1 else 0) / ↑(Fintype.card (ECRuntime.BitString n)) ≤
            (18 / (5 * (1 - p) ^ 2 * Real.log ↑n)) ^ 2 -/
#guard_msgs in
#check @ECRuntime.uniformBitString_sourceResidual_badMass_le



/-- info: @ECRuntime.oneMax_source_uniformFixedTarget_runtimeMean_lower : ∀ {n : ℕ} {p : ℝ},
  2 ≤ n →
    0 < p →
      p < 1 →
        p ≤ 1 / (√↑n * Real.log ↑n) →
          ∀ k ≤ n,
            ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊ ≤ k →
              have ell := ⌈↑n - min (↑n / Real.log ↑n) (1 / (p ^ 2 * ↑n * Real.log ↑n))⌉₊;
              ENNReal.ofReal
                  ((1 - 18 / (5 * (1 - p) ^ 2 * Real.log ↑n)) *
                      (ECRuntime.harmonicReal (n - ell) - ECRuntime.harmonicReal (n - k)) /
                    (p * (1 - p) ^ (n - 1))) ≤
                (2 ^ n)⁻¹ *
                  ∑ x,
                    ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition p ECRuntime.oneMaxReal)
                      {y | k ≤ ECRuntime.oneCount y} x -/
#guard_msgs in
#check @ECRuntime.oneMax_source_uniformFixedTarget_runtimeMean_lower



/-- info: ECRuntime.MuPlusOne.Population : ℕ → ℕ → Type -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.Population


/-- info: @ECRuntime.MuPlusOne.best : {mu n : ℕ} → ECRuntime.MuPlusOne.Population mu n → ℕ -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.best


/-- info: @ECRuntime.MuPlusOne.bestMultiplicity : {mu n : ℕ} → ECRuntime.MuPlusOne.Population mu n → ℕ -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.bestMultiplicity


/-- info: @ECRuntime.MuPlusOne.replace : {mu n : ℕ} →
  ECRuntime.MuPlusOne.Population mu n → ECRuntime.BitString n → Fin mu → ECRuntime.MuPlusOne.Population mu n -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.replace


/-- info: @ECRuntime.MuPlusOne.transition : {mu n : ℕ} → ℝ → ECRuntime.TransitionMatrix (ECRuntime.MuPlusOne.Population mu n) -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.transition


/-- info: @ECRuntime.MuPlusOne.transition_stochastic : ∀ {mu n : ℕ},
  0 < mu → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ECRuntime.IsStochastic (ECRuntime.MuPlusOne.transition p) -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.transition_stochastic


/-- info: @ECRuntime.MuPlusOne.transition_no_best_decrease : ∀ {mu n : ℕ} (p : ℝ) (P Q : ECRuntime.MuPlusOne.Population mu n),
  ECRuntime.MuPlusOne.best Q < ECRuntime.MuPlusOne.best P → ECRuntime.MuPlusOne.transition p P Q = 0 -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.transition_no_best_decrease


/-- info: @ECRuntime.MuPlusOne.cloneMass_lower : ∀ {mu n : ℕ},
  0 < mu →
    ∀ {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          ∀ (P : ECRuntime.MuPlusOne.Population mu n),
            ECRuntime.MuPlusOne.bestMultiplicity P < mu →
              ↑(ECRuntime.MuPlusOne.bestMultiplicity P) / ↑mu * (1 - p) ^ n ≤
                ECRuntime.finiteEventMass (ECRuntime.MuPlusOne.transition p P) fun Q =>
                  ECRuntime.MuPlusOne.best Q = ECRuntime.MuPlusOne.best P ∧
                    ECRuntime.MuPlusOne.bestMultiplicity P + 1 ≤ ECRuntime.MuPlusOne.bestMultiplicity Q -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.cloneMass_lower


/-- info: @ECRuntime.MuPlusOne.improvementMass_lower : ∀ {mu n : ℕ},
  0 < mu →
    ∀ {p : ℝ},
      0 ≤ p →
        p ≤ 1 →
          ∀ (P : ECRuntime.MuPlusOne.Population mu n),
            ↑(ECRuntime.MuPlusOne.bestMultiplicity P) / ↑mu * ↑(n - ECRuntime.MuPlusOne.best P) *
                (p * (1 - p) ^ (n - 1)) ≤
              ECRuntime.finiteEventMass (ECRuntime.MuPlusOne.transition p P) fun Q =>
                ECRuntime.MuPlusOne.best P < ECRuntime.MuPlusOne.best Q -/
#guard_msgs in
#check @ECRuntime.MuPlusOne.improvementMass_lower


/-- info: ECRuntime.MuPlusOne.WorstParentPolicy : ℕ → ℕ → Type
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.WorstParentPolicy


/-- info: @ECRuntime.MuPlusOne.WorstParentPolicy.weight : {mu n : ℕ} →
  ECRuntime.MuPlusOne.WorstParentPolicy mu n → ECRuntime.MuPlusOne.Population mu n → ECRuntime.BitString n → Fin mu → ℝ
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.WorstParentPolicy.weight


/-- info: @ECRuntime.MuPlusOne.WorstParentPolicy.nonneg : ∀ {mu n : ℕ} (self : ECRuntime.MuPlusOne.WorstParentPolicy mu n)
  (P : ECRuntime.MuPlusOne.Population mu n) (child : ECRuntime.BitString n) (w : Fin mu), 0 ≤ self.weight P child w
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.WorstParentPolicy.nonneg


/-- info: @ECRuntime.MuPlusOne.WorstParentPolicy.sum_eq_one : ∀ {mu n : ℕ} (self : ECRuntime.MuPlusOne.WorstParentPolicy mu n)
  (P : ECRuntime.MuPlusOne.Population mu n) (child : ECRuntime.BitString n), ∑ w, self.weight P child w = 1
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.WorstParentPolicy.sum_eq_one


/-- info: @ECRuntime.MuPlusOne.WorstParentPolicy.support : ∀ {mu n : ℕ} (self : ECRuntime.MuPlusOne.WorstParentPolicy mu n)
  (P : ECRuntime.MuPlusOne.Population mu n) (child : ECRuntime.BitString n) (w : Fin mu),
  self.weight P child w ≠ 0 → ∀ (i : Fin mu), ECRuntime.oneCount (P w) ≤ ECRuntime.oneCount (P i)
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.WorstParentPolicy.support


/-- info: @ECRuntime.MuPlusOne.uniformWorstParentPolicy : {mu n : ℕ} → 0 < mu → ECRuntime.MuPlusOne.WorstParentPolicy mu n
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.uniformWorstParentPolicy


/-- info: @ECRuntime.MuPlusOne.policyTransition : {mu n : ℕ} →
  ECRuntime.MuPlusOne.WorstParentPolicy mu n → ℝ → ECRuntime.TransitionMatrix (ECRuntime.MuPlusOne.Population mu n)
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition


/-- info: @ECRuntime.MuPlusOne.policyTransition_stochastic : ∀ {mu n : ℕ},
  0 < mu →
    ∀ (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n) {p : ℝ},
      0 ≤ p → p ≤ 1 → ECRuntime.IsStochastic (ECRuntime.MuPlusOne.policyTransition pi p)
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_stochastic


/-- info: @ECRuntime.MuPlusOne.policyTransition_no_best_decrease : ∀ {mu n : ℕ} (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n)
  (p : ℝ) (P Q : ECRuntime.MuPlusOne.Population mu n),
  ECRuntime.MuPlusOne.best Q < ECRuntime.MuPlusOne.best P → ECRuntime.MuPlusOne.policyTransition pi p P Q = 0
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_no_best_decrease


/-- info: @ECRuntime.MuPlusOne.policyTransition_no_flatBest_multiplicity_decrease : ∀ {mu n : ℕ}
  (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n) (p : ℝ) (P Q : ECRuntime.MuPlusOne.Population mu n),
  ECRuntime.MuPlusOne.best Q = ECRuntime.MuPlusOne.best P →
    ECRuntime.MuPlusOne.bestMultiplicity Q < ECRuntime.MuPlusOne.bestMultiplicity P →
      ECRuntime.MuPlusOne.policyTransition pi p P Q = 0
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_no_flatBest_multiplicity_decrease


/-- info: @ECRuntime.MuPlusOne.policyTransition_cloneMass_lower : ∀ {mu n : ℕ} (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n)
  {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (P : ECRuntime.MuPlusOne.Population mu n),
        ECRuntime.MuPlusOne.bestMultiplicity P < mu →
          ↑(ECRuntime.MuPlusOne.bestMultiplicity P) / ↑mu * (1 - p) ^ n ≤
            ECRuntime.finiteEventMass (ECRuntime.MuPlusOne.policyTransition pi p P) fun Q =>
              ECRuntime.MuPlusOne.best Q = ECRuntime.MuPlusOne.best P ∧
                ECRuntime.MuPlusOne.bestMultiplicity P + 1 ≤ ECRuntime.MuPlusOne.bestMultiplicity Q
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_cloneMass_lower


/-- info: @ECRuntime.MuPlusOne.policyTransition_improvementMass_lower : ∀ {mu n : ℕ}
  (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n) {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (P : ECRuntime.MuPlusOne.Population mu n),
        ↑(ECRuntime.MuPlusOne.bestMultiplicity P) / ↑mu * ↑(n - ECRuntime.MuPlusOne.best P) * (p * (1 - p) ^ (n - 1)) ≤
          ECRuntime.finiteEventMass (ECRuntime.MuPlusOne.policyTransition pi p P) fun Q =>
            ECRuntime.MuPlusOne.best P < ECRuntime.MuPlusOne.best Q
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_improvementMass_lower


/-- info: @ECRuntime.MuPlusOne.policyTransition_runtimeSup_le_phaseSum : ∀ {mu n : ℕ},
  0 < mu →
    ∀ (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n) {p : ℝ},
      0 < p →
        p < 1 →
          ∀ k ≤ n,
            ∀ (c : ℕ → ℕ),
              (∀ i < k, 1 ≤ c i ∧ c i ≤ mu) →
                ∀ (P : ECRuntime.MuPlusOne.Population mu n),
                  ECRuntime.runtimeSup (ECRuntime.MuPlusOne.policyTransition pi p) {Q | k ≤ ECRuntime.MuPlusOne.best Q}
                      P ≤
                    ENNReal.ofReal
                      (∑ i ∈ Finset.Ico (ECRuntime.MuPlusOne.best P) k,
                        (↑mu / (1 - p) ^ n * ∑ j ∈ Finset.Ico 1 (c i), (↑j)⁻¹ +
                          ↑mu / (↑(c i) * ↑(n - i) * p * (1 - p) ^ (n - 1))))
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_runtimeSup_le_phaseSum


/-- info: @ECRuntime.MuPlusOne.optimizedTakeover_sum_le_log : ∀ {n mu k : ℕ},
  0 < k →
    k ≤ n →
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico 1 (min mu ⌈↑n / ↑(n - i)⌉₊), (↑j)⁻¹ ≤
        2 * ↑k - 1 - ↑(n - k) * Real.log (↑n / (↑(n - k) + 1))
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.optimizedTakeover_sum_le_log


/-- info: @ECRuntime.MuPlusOne.optimizedWaiting_sum_le_harmonic : ∀ {n mu k : ℕ},
  0 < n →
    0 < mu →
      k ≤ n →
        have b := ⌊↑n * (1 - 1 / ↑mu)⌋₊;
        ∑ i ∈ Finset.range k, 1 / (↑(min mu ⌈↑n / ↑(n - i)⌉₊) * ↑(n - i)) ≤
          if k ≤ b + 1 then ↑k / ↑n
          else ↑(b + 1) / ↑n + (ECRuntime.harmonicReal (n - b - 1) - ECRuntime.harmonicReal (n - k)) / ↑mu
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.optimizedWaiting_sum_le_harmonic


/-- info: @ECRuntime.MuPlusOne.policyTransition_source_evaluationBound : ∀ {mu n : ℕ},
  0 < mu →
    ∀ (pi : ECRuntime.MuPlusOne.WorstParentPolicy mu n) {p : ℝ},
      0 < p →
        p < 1 →
          ∀ (k : ℕ),
            0 < k →
              k ≤ n →
                ∀ (P : ECRuntime.MuPlusOne.Population mu n),
                  have b := ⌊↑n * (1 - 1 / ↑mu)⌋₊;
                  have T := 2 * ↑k - 1 - ↑(n - k) * Real.log (↑n / (↑(n - k) + 1));
                  have W :=
                    if k ≤ b + 1 then ↑k / ↑n
                    else ↑(b + 1) / ↑n + (ECRuntime.harmonicReal (n - b - 1) - ECRuntime.harmonicReal (n - k)) / ↑mu;
                  ↑mu +
                      ECRuntime.runtimeSup (ECRuntime.MuPlusOne.policyTransition pi p)
                        {Q | k ≤ ECRuntime.MuPlusOne.best Q} P ≤
                    ↑mu + ENNReal.ofReal (↑mu / (1 - p) ^ n * T + ↑mu / (p * (1 - p) ^ (n - 1)) * W)
-/
#guard_msgs in
#check @ECRuntime.MuPlusOne.policyTransition_source_evaluationBound


/-- info: @ECRuntime.minOneMax_largeJumpProbability_le : ∀ {n : ℕ} {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (x : ECRuntime.BitString n),
        (∑ y,
            if ECRuntime.oneCount x / 2 < ECRuntime.oneCount x - ECRuntime.oneCount y then
              ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y
            else 0) ≤
          ↑((ECRuntime.oneCount x).choose (ECRuntime.oneCount x / 2 + 1)) * p ^ (ECRuntime.oneCount x / 2 + 1)
-/
#guard_msgs in
#check @ECRuntime.minOneMax_largeJumpProbability_le


/-- info: @ECRuntime.minOneMax_weightedLargeJumpProbability_le : ∀ {n : ℕ} (x : ECRuntime.BitString n),
  2 ≤ ECRuntime.oneCount x →
    2 * ECRuntime.oneCount x ≤ n →
      (↑(ECRuntime.oneCount x) *
          ∑ y,
            if ECRuntime.oneCount x / 2 < ECRuntime.oneCount x - ECRuntime.oneCount y then
              ECRuntime.onePlusOneTransition (1 / ↑n) (fun z => -↑(ECRuntime.oneCount z)) x y
            else 0) ≤
        9 / ↑n ^ 2
-/
#guard_msgs in
#check @ECRuntime.minOneMax_weightedLargeJumpProbability_le


/-- info: ECRuntime.log_div_le_half_scaled_harmonicGap : ∀ (i j : ℕ),
  2 ≤ i →
    ↑i / 2 ≤ ↑j → j ≤ i → Real.log (↑i / ↑j) ≤ (1 + 2 / ↑i) * (ECRuntime.harmonicReal i - ECRuntime.harmonicReal j)
-/
#guard_msgs in
#check @ECRuntime.log_div_le_half_scaled_harmonicGap


/-- info: ECRuntime.hasDerivAt_sourceOneMaxPotential : ∀ (N x : ℝ),
  0 < N →
    0 < x →
      HasDerivAt (fun t => 2 * Real.log (√t + 2) - Real.log (N + 16 * t + 32 * √t))
        ((N - 16 * √x - 32) / (√x * (√x + 2) * (N + 16 * x + 32 * √x))) x
-/
#guard_msgs in
#check @ECRuntime.hasDerivAt_sourceOneMaxPotential


/-- info: ECRuntime.sourceOneMaxPotential_goodJump_le : ∀ (N : ℝ) (i j : ℕ),
  256 ≤ N →
    2 ≤ i →
      ↑i ≤ N / 3 + 1 →
        ↑i / 2 ≤ ↑j →
          j ≤ i →
            2 * Real.log (√↑i + 2) - Real.log (N + 16 * ↑i + 32 * √↑i) -
                (2 * Real.log (√↑j + 2) - Real.log (N + 16 * ↑j + 32 * √↑j)) ≤
              √↑i / (√↑i + 2) / (1 + 8 * ↑i / N) * (1 + 2 / ↑i) * (ECRuntime.harmonicReal i - ECRuntime.harmonicReal j)
-/
#guard_msgs in
#check @ECRuntime.sourceOneMaxPotential_goodJump_le


/-- info: ECRuntime.sourceOneMax_clippedPotential_bounds : ∀ (N r : ℝ),
  256 ≤ N →
    1 ≤ r →
      r ≤ N / 3 →
        have F := fun x => 2 * Real.log (√x + 2) - Real.log (N + 16 * x + 32 * √x);
        have V := fun i => F (max r (min (N / 3) ↑i)) - F r;
        (∀ (i : ℕ), 0 ≤ V i) ∧ (∀ (i : ℕ), ↑i ≤ r → V i = 0) ∧ ∀ (i j : ℕ), j ≤ i → 0 ≤ V i - V j ∧ V i - V j ≤ ↑i
-/
#guard_msgs in
#check @ECRuntime.sourceOneMax_clippedPotential_bounds



/-- info: @ECRuntime.minOneMax_expectedClippedPotentialProgress_le : ∀ {n : ℕ} (x : ECRuntime.BitString n) (r : ℝ),
  256 ≤ n →
    1 ≤ r →
      r ≤ ↑n / 3 →
        r < ↑(ECRuntime.oneCount x) →
          ↑(ECRuntime.oneCount x) ≤ ↑n / 3 + 1 →
            have i := ECRuntime.oneCount x;
            have N := ↑n;
            have p := 1 / N;
            have F := fun t => 2 * Real.log (√t + 2) - Real.log (N + 16 * t + 32 * √t);
            have V := fun j => F (max r (min (N / 3) ↑j)) - F r;
            ∑ y,
                ECRuntime.onePlusOneTransition p (fun z => -↑(ECRuntime.oneCount z)) x y *
                  (V i - V (ECRuntime.oneCount y)) ≤
              √↑i / (√↑i + 2) / (1 + 8 * ↑i / N) * (1 + 2 / ↑i) *
                  (p * (1 - p) ^ (n - 1) * (1 + p / (1 - p) + ↑(n - i) * (p / (1 - p)) ^ 2) ^ i) +
                9 / N ^ 2 -/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedClippedPotentialProgress_le


/-- info: @ECRuntime.minOneMax_expectedClippedPotentialProgress_le_sharp : ∀ {n : ℕ} (x : ECRuntime.BitString n) (r : ℝ),
  4096 ≤ n →
    1 ≤ r →
      r ≤ ↑n / 3 →
        r < ↑(ECRuntime.oneCount x) →
          ↑(ECRuntime.oneCount x) ≤ ↑n / 3 + 1 →
            have N := ↑n;
            have F := fun t => 2 * Real.log (√t + 2) - Real.log (N + 16 * t + 32 * √t);
            have V := fun j => F (max r (min (N / 3) ↑j)) - F r;
            ∑ y,
                ECRuntime.onePlusOneTransition (1 / N) (fun z => -↑(ECRuntime.oneCount z)) x y *
                  (V (ECRuntime.oneCount x) - V (ECRuntime.oneCount y)) ≤
              1 / (Real.exp 1 * N) -/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedClippedPotentialProgress_le_sharp


/-- info: @ECRuntime.minOneMax_expectedClippedPotentialProgress_le_global : ∀ {n : ℕ} (x : ECRuntime.BitString n) (r : ℝ),
  4096 ≤ n →
    1 ≤ r →
      r ≤ ↑n / 3 →
        have N := ↑n;
        have F := fun t => 2 * Real.log (√t + 2) - Real.log (N + 16 * t + 32 * √t);
        have V := fun j => F (max r (min (N / 3) ↑j)) - F r;
        ∑ y,
            ECRuntime.onePlusOneTransition (1 / N) (fun z => -↑(ECRuntime.oneCount z)) x y *
              (V (ECRuntime.oneCount x) - V (ECRuntime.oneCount y)) ≤
          1 / (Real.exp 1 * N) -/
#guard_msgs in
#check @ECRuntime.minOneMax_expectedClippedPotentialProgress_le_global


/-- info: @ECRuntime.oneMax_source_T16_uniformRuntimeMean_lower : ∀ {n : ℕ},
  4096 ≤ n →
    ∀ (k : ℕ),
      2 * ↑n / 3 < ↑k →
        k < n →
          ENNReal.ofReal
              ((1 - Real.log ↑n / ↑n ^ 2) * Real.exp 1 * ↑n *
                (2 * Real.log ((√(↑n / 3) + 2) / (√↑(n - k) + 2)) +
                  Real.log ((↑n + 16 * ↑(n - k) + 32 * √↑(n - k)) / (↑n + 16 * (↑n / 3) + 32 * √(↑n / 3))))) ≤
            (2 ^ n)⁻¹ *
              ∑ x,
                ECRuntime.runtimeSup (ECRuntime.onePlusOneTransition (1 / ↑n) ECRuntime.oneMaxReal)
                  {y | k ≤ ECRuntime.oneCount y} x -/
#guard_msgs in
#check @ECRuntime.oneMax_source_T16_uniformRuntimeMean_lower


/-- info: @ECRuntime.adapted_stopped_conditionalDrift_identity : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (τ : Ω → WithTop ℕ),
      MeasureTheory.IsStoppingTime ℱ τ →
        ∀ (m : ℕ),
          (∀ t ≤ m, MeasureTheory.Integrable (X t) μ) →
            μ[X 0 - MeasureTheory.stoppedProcess X τ m | ↑ℱ 0] =ᵐ[μ]
              ∑ t ∈ Finset.range m, μ[{ω | ↑t < τ ω}.indicator (X t - μ[X (t + 1) | ↑ℱ t]) | ↑ℱ 0] -/
#guard_msgs in
#check @ECRuntime.adapted_stopped_conditionalDrift_identity


/-- info: @ECRuntime.adapted_stopped_conditionalDrift_bounds : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (τ : Ω → WithTop ℕ),
      MeasureTheory.IsStoppingTime ℱ τ →
        ∀ (m : ℕ),
          (∀ t ≤ m, MeasureTheory.Integrable (X t) μ) →
            ∀ (δlo δhi : ℝ),
              have C := MeasureTheory.stoppedProcess (fun t x => ↑t) τ m;
              ((∀ t < m, ∀ᵐ (ω : Ω) ∂μ, ↑t < τ ω → δlo ≤ X t ω - μ[X (t + 1) | ↑ℱ t] ω) →
                  ∀ᵐ (ω : Ω) ∂μ, δlo * μ[C | ↑ℱ 0] ω ≤ μ[X 0 - MeasureTheory.stoppedProcess X τ m | ↑ℱ 0] ω) ∧
                ((∀ t < m, ∀ᵐ (ω : Ω) ∂μ, ↑t < τ ω → X t ω - μ[X (t + 1) | ↑ℱ t] ω ≤ δhi) →
                  ∀ᵐ (ω : Ω) ∂μ, μ[X 0 - MeasureTheory.stoppedProcess X τ m | ↑ℱ 0] ω ≤ δhi * μ[C | ↑ℱ 0] ω) -/
#guard_msgs in
#check @ECRuntime.adapted_stopped_conditionalDrift_bounds


/-- info: @ECRuntime.adapted_firstHit_conditionalRuntime_le_extendedBudget : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (k δ : ℝ),
        0 < δ →
          (∀ (t : ℕ),
              ∀ᵐ (ω : Ω) ∂μ, ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω → δ ≤ X t ω - μ[X (t + 1) | ↑ℱ t] ω) →
            have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
            have Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω;
            ∀ᵐ (ω : Ω) ∂μ,
              ENNReal.ofReal δ * μ⁻[fun ω => ↑(T ω) | ↑ℱ 0] ω ≤ μ⁻[fun ω => ENNReal.ofReal (X 0 ω - Y ω) | ↑ℱ 0] ω -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_conditionalRuntime_le_extendedBudget


/-- info: @ECRuntime.adapted_firstHit_conditionalRuntime_le_residual : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (k δ : ℝ),
        0 < δ →
          (∀ (t : ℕ),
              ∀ᵐ (ω : Ω) ∂μ, ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω → δ ≤ X t ω - μ[X (t + 1) | ↑ℱ t] ω) →
            have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
            have Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω;
            MeasureTheory.Integrable Y μ →
              ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                  MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                    ∀ᵐ (ω : Ω) ∂μ, μ[fun ω => ↑(T ω).untopA | ↑ℱ 0] ω ≤ (X 0 ω - μ[Y | ↑ℱ 0] ω) / δ -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_conditionalRuntime_le_residual


/-- info: @ECRuntime.adapted_firstHit_conditionalAbsoluteVariation_le_clock : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (k : ℝ) (c : NNReal),
      (∀ (t : ℕ),
          ∀ᵐ (ω : Ω) ∂μ,
            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
              μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑ℱ t] ω ≤ ↑c) →
        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
        ∀ᵐ (ω : Ω) ∂μ,
          μ⁻[fun ω => ∑' (t : ℕ), if ↑t < T ω then ENNReal.ofReal |X (t + 1) ω - X t ω| else 0 | ↑ℱ 0] ω ≤
            ↑c * μ⁻[fun ω => ↑(T ω) | ↑ℱ 0] ω -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_conditionalAbsoluteVariation_le_clock


/-- info: @ECRuntime.adapted_firstHit_variation_integrable_on_clockSlice : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (k : ℝ) (c M : NNReal),
      (∀ (t : ℕ),
          ∀ᵐ (ω : Ω) ∂μ,
            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
              μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑ℱ t] ω ≤ ↑c) →
        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
        have R := fun ω => ↑(T ω);
        have V := fun ω => ∑' (t : ℕ), if ↑t < T ω then ENNReal.ofReal |X (t + 1) ω - X t ω| else 0;
        have A := {ω | μ⁻[R | ↑ℱ 0] ω ≤ ↑M};
        ∫⁻ (ω : Ω) in A, R ω ∂μ ≤ ↑M ∧
          ∫⁻ (ω : Ω) in A, V ω ∂μ ≤ ↑c * ↑M ∧
            (∀ᵐ (ω : Ω) ∂μ.restrict A, T ω ≠ ⊤) ∧
              (∀ᵐ (ω : Ω) ∂μ.restrict A, V ω ≠ ⊤) ∧ MeasureTheory.Integrable (fun ω => (V ω).toReal) (μ.restrict A) -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_variation_integrable_on_clockSlice


/-- info: @ECRuntime.adapted_firstHit_stoppedResidual_dominated_on_clockSlice : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (k : ℝ) (c M : NNReal),
      (∀ (t : ℕ),
          ∀ᵐ (ω : Ω) ∂μ,
            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
              μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑ℱ t] ω ≤ ↑c) →
        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
        have V := fun ω => ∑' (t : ℕ), if ↑t < T ω then ENNReal.ofReal |X (t + 1) ω - X t ω| else 0;
        have A := {ω | μ⁻[fun ω => ↑(T ω) | ↑ℱ 0] ω ≤ ↑M};
        have Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω;
        have B := fun ω => X 0 ω - Y ω;
        (∀ (m : ℕ) (ω : Ω), V ω ≠ ⊤ → |X 0 ω - MeasureTheory.stoppedProcess X T m ω| ≤ (V ω).toReal) ∧
          (∀ (m : ℕ), MeasureTheory.Integrable (X 0 - MeasureTheory.stoppedProcess X T m) (μ.restrict A)) ∧
            MeasureTheory.Integrable B (μ.restrict A) ∧
              Filter.Tendsto (fun m => ∫ (ω : Ω) in A, X 0 ω - MeasureTheory.stoppedProcess X T m ω ∂μ) Filter.atTop
                (nhds (∫ (ω : Ω) in A, B ω ∂μ)) -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_stoppedResidual_dominated_on_clockSlice


/-- info: @ECRuntime.adapted_firstHit_maskedSteps_integrable_and_finiteDrift : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (k : ℝ) (c : NNReal) (δ : ℝ),
      (∀ (t : ℕ),
          ∀ᵐ (ω : Ω) ∂μ,
            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
              μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑ℱ t] ω ≤ ↑c) →
        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
        have J := fun t => {ω | ↑t < T ω}.indicator (X t - X (t + 1));
        (∀ (t : ℕ), MeasureTheory.Integrable (J t) μ) ∧
          ((∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, ↑t < T ω → μ[J t | ↑ℱ t] ω ≤ δ) →
            ∀ (m : ℕ),
              ∀ᵐ (ω : Ω) ∂μ,
                μ[X 0 - MeasureTheory.stoppedProcess X T m | ↑ℱ 0] ω ≤
                  δ * μ[MeasureTheory.stoppedProcess (fun t x => ↑t) T m | ↑ℱ 0] ω) -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_maskedSteps_integrable_and_finiteDrift


/-- info: @ECRuntime.adapted_firstHit_conditionalRuntime_ge_extendedBudget : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    ∀ (k : ℝ) (c : NNReal) (δ : ℝ),
      0 < δ →
        (∀ (t : ℕ),
            ∀ᵐ (ω : Ω) ∂μ,
              ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
                μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑ℱ t] ω ≤ ↑c) →
          have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
          have J := fun t => {ω | ↑t < T ω}.indicator (X t - X (t + 1));
          have Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω;
          have B := fun ω => X 0 ω - Y ω;
          (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, ↑t < T ω → μ[J t | ↑ℱ t] ω ≤ δ) →
            ∀ᵐ (ω : Ω) ∂μ, μ⁻[fun ω => ENNReal.ofReal (B ω) | ↑ℱ 0] ω ≤ ENNReal.ofReal δ * μ⁻[fun ω => ↑(T ω) | ↑ℱ 0] ω -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_conditionalRuntime_ge_extendedBudget


/-- info: @ECRuntime.adapted_strictFirstHit_multiplicative_conditionalRuntime_upper : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (a δ : ℝ),
        0 < a →
          0 < δ →
            (∀ᵐ (ω : Ω) ∂μ, a ≤ X 0 ω) →
              (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, ↑t ≤ MeasureTheory.hittingAfter X (Set.Iio a) 0 ω → 0 ≤ X t ω) →
                (∀ (t : ℕ),
                    ∀ᵐ (ω : Ω) ∂μ,
                      ↑t < MeasureTheory.hittingAfter X (Set.Iio a) 0 ω → δ * X t ω ≤ X t ω - μ[X (t + 1) | ↑ℱ t] ω) →
                  ∀ᵐ (ω : Ω) ∂μ,
                    ENNReal.ofReal δ * μ⁻[fun ω => ↑(MeasureTheory.hittingAfter X (Set.Iio a) 0 ω) | ↑ℱ 0] ω ≤
                      ENNReal.ofReal (1 + Real.log (X 0 ω / a)) -/
#guard_msgs in
#check @ECRuntime.adapted_strictFirstHit_multiplicative_conditionalRuntime_upper


/-- info: ECRuntime.thresholdLogPotential : ℝ → ℝ → ℝ -/
#guard_msgs in
#check @ECRuntime.thresholdLogPotential


/-- info: ECRuntime.thresholdIntegralPotential : ℝ → (ℝ → ℝ) → ℝ → ℝ -/
#guard_msgs in
#check @ECRuntime.thresholdIntegralPotential


/-- info: @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_upper : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted ℱ X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (a : ℝ),
        0 ≤ a →
          ∀ (h : ℝ → ℝ),
            MonotoneOn h (Set.Ici a) →
              (∀ (x : ℝ), a ≤ x → 0 < h x) →
                (∀ᵐ (ω : Ω) ∂μ, a ≤ X 0 ω) →
                  (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, ↑t ≤ MeasureTheory.hittingAfter X (Set.Iio a) 0 ω → 0 ≤ X t ω) →
                    (∀ (t : ℕ),
                        ∀ᵐ (ω : Ω) ∂μ,
                          ↑t < MeasureTheory.hittingAfter X (Set.Iio a) 0 ω →
                            h (X t ω) ≤ X t ω - μ[X (t + 1) | ↑ℱ t] ω) →
                      ∀ᵐ (ω : Ω) ∂μ,
                        μ⁻[fun ω => ↑(MeasureTheory.hittingAfter X (Set.Iio a) 0 ω) | ↑ℱ 0] ω ≤
                          ENNReal.ofReal (a / h a + ∫ (z : ℝ) in a..X 0 ω, 1 / h z) -/
#guard_msgs in
#check @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_upper


/-- info: @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_overshoot : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (F : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted F X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (a : ℝ) (h : ℝ → ℝ),
        MonotoneOn h (Set.Ici a) →
          (∀ (x : ℝ), a ≤ x → 0 < h x) →
            (∀ᵐ (ω : Ω) ∂μ, a ≤ X 0 ω) →
              (∀ (t : ℕ),
                  ∀ᵐ (ω : Ω) ∂μ,
                    ↑t < MeasureTheory.hittingAfter X (Set.Iio a) 0 ω → h (X t ω) ≤ X t ω - μ[X (t + 1) | ↑F t] ω) →
                have T := MeasureTheory.hittingAfter X (Set.Iio a) 0;
                have Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω;
                ∀ᵐ (ω : Ω) ∂μ,
                  μ⁻[fun ω => ↑(T ω) | ↑F 0] ω ≤
                    μ⁻[fun ω => ENNReal.ofReal ((a - Y ω) / h a + ∫ (z : ℝ) in a..X 0 ω, 1 / h z) | ↑F 0] ω
-/
#guard_msgs in
#check @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_overshoot


/-- info: @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_residual : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (F : MeasureTheory.Filtration ℕ inst)
  (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted F X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (a : ℝ) (h : ℝ → ℝ),
        MonotoneOn h (Set.Ici a) →
          (∀ (x : ℝ), a ≤ x → 0 < h x) →
            (∀ᵐ (ω : Ω) ∂μ, a ≤ X 0 ω) →
              (∀ (t : ℕ),
                  ∀ᵐ (ω : Ω) ∂μ,
                    ↑t < MeasureTheory.hittingAfter X (Set.Iio a) 0 ω → h (X t ω) ≤ X t ω - μ[X (t + 1) | ↑F t] ω) →
                have T := MeasureTheory.hittingAfter X (Set.Iio a) 0;
                have Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω;
                MeasureTheory.Integrable Y μ →
                  ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                    (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                      MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                        ∀ᵐ (ω : Ω) ∂μ,
                          μ[fun ω => ↑(T ω).untopA | ↑F 0] ω ≤
                            (a - μ[Y | ↑F 0] ω) / h a + ∫ (z : ℝ) in a..X 0 ω, 1 / h z
-/
#guard_msgs in
#check @ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_residual


/-- info: @ECRuntime.edgeSubsetGraph : {V : Type u_1} → {m : ℕ} → (Fin m → V × V) → ECRuntime.BitString m → SimpleGraph V
-/
#guard_msgs in
#check @ECRuntime.edgeSubsetGraph


/-- info: @ECRuntime.edgeSubsetFitness : {V : Type u_1} → {m : ℕ} → (Fin m → V × V) → (Fin m → ℝ) → ℝ → ECRuntime.BitString m → ℝ
-/
#guard_msgs in
#check @ECRuntime.edgeSubsetFitness


/-- info: @ECRuntime.edgeSubset_selected_components_le : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (x : ECRuntime.BitString m) (mask : ECRuntime.MutationMask m),
          Nat.card
              (ECRuntime.edgeSubsetGraph ends
                  (ECRuntime.selectedAfterMask (ECRuntime.edgeSubsetFitness ends w penalty) x
                    mask)).ConnectedComponent ≤
            Nat.card (ECRuntime.edgeSubsetGraph ends x).ConnectedComponent
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_selected_components_le


/-- info: @ECRuntime.edgeSubset_selected_singleton_bridge : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (x : ECRuntime.BitString m) (i : Fin m),
          x i = false →
            ¬(ECRuntime.edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2 →
              ECRuntime.selectedAfterMask (ECRuntime.edgeSubsetFitness ends w penalty) x {i} =
                  ECRuntime.mutateWithMask x {i} ∧
                Nat.card
                    (ECRuntime.edgeSubsetGraph ends
                        (ECRuntime.selectedAfterMask (ECRuntime.edgeSubsetFitness ends w penalty) x
                          {i})).ConnectedComponent <
                  Nat.card (ECRuntime.edgeSubsetGraph ends x).ConnectedComponent
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_selected_singleton_bridge


/-- info: @ECRuntime.edgeSubset_components_le_useful_card_add_one : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (x : ECRuntime.BitString m),
  (ECRuntime.edgeSubsetGraph ends fun x => true).Connected →
    Nat.card (ECRuntime.edgeSubsetGraph ends x).ConnectedComponent ≤
      Nat.card { i // ¬(ECRuntime.edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2 } + 1
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_components_le_useful_card_add_one


/-- info: @ECRuntime.edgeSubset_transition_component_drift : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation m) (x : ECRuntime.BitString m),
          (ECRuntime.edgeSubsetGraph ends fun x => true).Connected →
            have C := fun y => ↑(Nat.card (ECRuntime.edgeSubsetGraph ends y).ConnectedComponent);
            (C x - 1) * (law.oneBitMass / ↑m) ≤
              C x - ∑ y, law.transition (ECRuntime.edgeSubsetFitness ends w penalty) x y * C y
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_transition_component_drift


/-- info: @ECRuntime.edgeSubset_fixedTarget_runtimeSup_upper : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation m),
          0 < law.oneBitMass / ↑m →
            (ECRuntime.edgeSubsetGraph ends fun x => true).Connected →
              ∀ (k : ℕ),
                0 < k →
                  ∀ (x : ECRuntime.BitString m),
                    ECRuntime.runtimeSup (law.transition (ECRuntime.edgeSubsetFitness ends w penalty))
                        {y | Nat.card (ECRuntime.edgeSubsetGraph ends y).ConnectedComponent ≤ k} x ≤
                      ENNReal.ofReal
                        (if Nat.card (ECRuntime.edgeSubsetGraph ends x).ConnectedComponent ≤ k then 0
                        else
                          (1 +
                              Real.log ((↑(Nat.card (ECRuntime.edgeSubsetGraph ends x).ConnectedComponent) - 1) / ↑k)) /
                            (law.oneBitMass / ↑m))
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_fixedTarget_runtimeSup_upper


/-- info: @ECRuntime.edgeSubset_uniform_fixedTarget_runtimeMean_upper : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (law : ECRuntime.StaticUnaryUnbiasedMutation m),
          0 < law.oneBitMass / ↑m →
            (ECRuntime.edgeSubsetGraph ends fun x => true).Connected →
              2 ≤ m →
                ∀ (k : ℕ),
                  0 < k →
                    k ≤ m →
                      (2 ^ m)⁻¹ *
                          ∑ x,
                            ECRuntime.runtimeSup (law.transition (ECRuntime.edgeSubsetFitness ends w penalty))
                              {y | Nat.card (ECRuntime.edgeSubsetGraph ends y).ConnectedComponent ≤ k} x ≤
                        ENNReal.ofReal ((1 + Real.log ((↑m - 1) / ↑k)) / (law.oneBitMass / ↑m))
-/
#guard_msgs in
#check @ECRuntime.edgeSubset_uniform_fixedTarget_runtimeMean_upper



/-- info: @ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual : ∀ {Ω : Type u_1}
  [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (F : MeasureTheory.Filtration ℕ inst) (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted F X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (D : Set ℝ),
        (∀ x ∈ D, 0 ≤ x) →
          (∀ (t : ℕ) (ω : Ω), X t ω ∈ D) →
            ∀ k ∈ D,
              k < sInf (D ∩ Set.Ioi k) →
                (∀ᵐ (ω : Ω) ∂μ, sInf (D ∩ Set.Ioi k) ≤ X 0 ω) →
                  ∀ (δ : ℝ),
                    0 < δ →
                      (∀ (t : ℕ),
                          ∀ᵐ (ω : Ω) ∂μ,
                            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
                              δ * X t ω ≤ X t ω - μ[X (t + 1) | ↑F t] ω) →
                        have a := sInf (D ∩ Set.Ioi k);
                        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
                        have Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω;
                        ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                          (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                            MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                              ∀ᵐ (ω : Ω) ∂μ,
                                μ[fun ω => ↑(T ω).untopA | ↑F 0] ω ≤ (1 - μ[Y | ↑F 0] ω / a + Real.log (X 0 ω / a)) / δ -/
#guard_msgs in
#check @ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual



/-- info: @ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos : ∀ {Ω : Type u_1}
  [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (F : MeasureTheory.Filtration ℕ inst) (X : ℕ → Ω → ℝ),
  MeasureTheory.StronglyAdapted F X →
    (∀ (t : ℕ), MeasureTheory.Integrable (X t) μ) →
      ∀ (D : Set ℝ),
        (∀ x ∈ D, 0 ≤ x) →
          (∀ (t : ℕ) (ω : Ω), X t ω ∈ D) →
            ∀ k ∈ D,
              0 < sInf (D ∩ Set.Ioi k) →
                (∀ᵐ (ω : Ω) ∂μ, sInf (D ∩ Set.Ioi k) ≤ X 0 ω) →
                  ∀ (δ : ℝ),
                    0 < δ →
                      (∀ (t : ℕ),
                          ∀ᵐ (ω : Ω) ∂μ,
                            ↑t < MeasureTheory.hittingAfter X (Set.Iic k) 0 ω →
                              δ * X t ω ≤ X t ω - μ[X (t + 1) | ↑F t] ω) →
                        have a := sInf (D ∩ Set.Ioi k);
                        have T := MeasureTheory.hittingAfter X (Set.Iic k) 0;
                        have Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω;
                        ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                          (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                            MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                              ∀ᵐ (ω : Ω) ∂μ,
                                μ[fun ω => ↑(T ω).untopA | ↑F 0] ω ≤ (1 - μ[Y | ↑F 0] ω / a + Real.log (X 0 ω / a)) / δ -/
#guard_msgs in
#check @ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos



/-- info: @ECRuntime.adapted_fitnessLevels_conditionalRuntime_upper : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (F : MeasureTheory.Filtration ℕ inst) (n : ℕ)
  (p : ℕ → ℝ),
  (∀ i < n, 0 < p i) →
    ∀ (L : ℕ → Ω → ℕ),
      MeasureTheory.StronglyAdapted F L →
        (∀ (t : ℕ) (ω : Ω), L t ω ≤ n) →
          (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, L t ω ≤ L (t + 1) ω) →
            (∀ (t : ℕ),
                ∀ᵐ (ω : Ω) ∂μ, L t ω < n → p (L t ω) ≤ μ[fun ω => if L t ω < L (t + 1) ω then 1 else 0 | ↑F t] ω) →
              have R := fun i => ∑ j ∈ Finset.Ico i n, (p j)⁻¹;
              have T := MeasureTheory.hittingAfter L {n} 0;
              ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                  MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                    (∀ᵐ (ω : Ω) ∂μ, μ[fun ω => ↑(T ω).untopA | ↑F 0] ω ≤ R (L 0 ω)) ∧
                      ∫⁻ (ω : Ω), ↑(T ω) ∂μ ≤ ∑ i ∈ Finset.range n, μ {ω | L 0 ω = i} * ENNReal.ofReal (R i) -/
#guard_msgs in
#check @ECRuntime.adapted_fitnessLevels_conditionalRuntime_upper


/-- info: @ECRuntime.fitnessLevels_initialMean_le_total : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (n : ℕ) (p : ℕ → ℝ),
  (∀ i < n, 0 < p i) →
    ∀ (L : Ω → ℕ),
      Measurable L →
        (∀ (ω : Ω), L ω ≤ n) →
          have R := fun i => ∑ j ∈ Finset.Ico i n, (p j)⁻¹;
          ∑ i ∈ Finset.range n, μ {ω | L ω = i} * ENNReal.ofReal (R i) ≤ ENNReal.ofReal (R 0) -/
#guard_msgs in
#check @ECRuntime.fitnessLevels_initialMean_le_total



/-- info: ECRuntime.refinedFitnessLevels_potential_certificate : ∀ (n : ℕ) (s : ℕ → ℝ),
  (∀ i < n, 0 < s i) →
    ∀ χ ∈ Set.Icc 0 1,
      (∀ (i : ℕ), i + 1 < n → (1 - χ) * s i ≤ s (i + 1)) →
        ∀ (γ : ℕ → ℕ → ℝ),
          (∀ i < n, ∑ j ∈ Finset.Ico (i + 1) (n + 1), γ i j = 1) →
            (∀ (i j : ℕ), i < j → j < n → γ i j ≤ χ * ∑ k ∈ Finset.Ico j (n + 1), γ i k) →
              have a := fun k => if k < n then (s k)⁻¹ else 0;
              have G := fun i => a i + χ * ∑ k ∈ Finset.Ico (i + 1) n, a k;
              Antitone G ∧
                (∀ (i : ℕ), 0 ≤ G i ∧ G i ≤ G 0 ∧ (G i = 0 ↔ n ≤ i)) ∧
                  ∀ i < n,
                    ∀ (q : ℕ → ℝ),
                      (∀ (j : ℕ), i < j → j ≤ n → s i * γ i j ≤ q j) →
                        1 ≤ ∑ j ∈ Finset.Ico (i + 1) (n + 1), q j * (G i - G j) -/
#guard_msgs in
#check @ECRuntime.refinedFitnessLevels_potential_certificate



/-- info: @ECRuntime.adapted_refinedFitnessLevels_conditionalRuntime_upper : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (F : MeasureTheory.Filtration ℕ inst) (n : ℕ)
  (s : ℕ → ℝ),
  (∀ i < n, 0 < s i) →
    ∀ χ ∈ Set.Icc 0 1,
      (∀ (i : ℕ), i + 1 < n → (1 - χ) * s i ≤ s (i + 1)) →
        ∀ (γ : ℕ → ℕ → ℝ),
          (∀ i < n, ∑ j ∈ Finset.Ico (i + 1) (n + 1), γ i j = 1) →
            (∀ (i j : ℕ), i < j → j < n → γ i j ≤ χ * ∑ k ∈ Finset.Ico j (n + 1), γ i k) →
              ∀ (L : ℕ → Ω → ℕ),
                MeasureTheory.StronglyAdapted F L →
                  (∀ (t : ℕ) (ω : Ω), L t ω ≤ n) →
                    (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, L t ω ≤ L (t + 1) ω) →
                      (∀ (t : ℕ),
                          ∀ᵐ (ω : Ω) ∂μ,
                            ∀ (j : ℕ),
                              L t ω < j →
                                j ≤ n →
                                  s (L t ω) * γ (L t ω) j ≤ μ[fun ω => if L (t + 1) ω = j then 1 else 0 | ↑F t] ω) →
                        have a := fun k => if k < n then (s k)⁻¹ else 0;
                        have G := fun i => a i + χ * ∑ k ∈ Finset.Ico (i + 1) n, a k;
                        have T := MeasureTheory.hittingAfter L {n} 0;
                        ∫⁻ (ω : Ω), ↑(T ω) ∂μ < ⊤ ∧
                          (∀ᵐ (ω : Ω) ∂μ, T ω ≠ ⊤) ∧
                            MeasureTheory.Integrable (fun ω => ↑(T ω).untopA) μ ∧
                              (∀ᵐ (ω : Ω) ∂μ, μ[fun ω => ↑(T ω).untopA | ↑F 0] ω ≤ G (L 0 ω)) ∧
                                ∫⁻ (ω : Ω), ↑(T ω) ∂μ ≤ ∑ i ∈ Finset.range n, μ {ω | L 0 ω = i} * ENNReal.ofReal (G i) -/
#guard_msgs in
#check @ECRuntime.adapted_refinedFitnessLevels_conditionalRuntime_upper

namespace ECRuntimeTest
open scoped BigOperators ENNReal
open Filter
open ECRuntime ECRuntime.StaticUnaryUnbiasedMutation

/-- A genuine dimension-one one-bit law witnesses all fixed-target premises. -/
example :
    runtimeSup ((uniformOneBitLaw (n := 1) (by decide)).transition oneMaxReal)
      (oneMaxEAZeroAtMost (n := 1) 0) (allZeros 1) ≤ ENNReal.ofReal 1 := by
  let law := uniformOneBitLaw (n := 1) (by decide)
  have hp : 0 < law.oneBitMass := by
    dsimp [law]
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := law.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic
    (by decide) hp 0 (allZeros 1) (by simp [oneMaxPotential])
  simpa [law, oneMaxPotential, uniformOneBitLaw_oneBitMass, harmonicReal] using h

/-- The score target agrees with the residual-zero target on a concrete run. -/
example :
    runtimeSup ((uniformOneBitLaw (n := 1) (by decide)).transition oneMaxReal)
      ({x : BitString 1 | 1 ≤ oneMax x} : Set (BitString 1)) (allZeros 1) ≤
      ENNReal.ofReal 1 := by
  have hp : 0 < (uniformOneBitLaw (n := 1) (by decide)).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := (uniformOneBitLaw (n := 1) (by decide)).oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic
    (by decide) hp 1 (by decide)
  simpa [uniformOneBitLaw_oneBitMass, harmonicReal] using h

/-- The finite truncation error can be strictly positive. -/
example : binomialHarmonicUpperTargetCorrection 2 1 = 1 / 4 := by
  norm_num [binomialHarmonicUpperTargetCorrection, harmonicReal, harmonic,
    Finset.sum_Icc_succ_top]

/-- Real half-dimension also covers an odd-dimensional positive correction. -/
example : binomialHarmonicUpperTargetCorrection 3 2 = 1 / 8 := by
  norm_num [binomialHarmonicUpperTargetCorrection, harmonicReal, harmonic,
    Finset.sum_Icc_succ_top]

/-- Targets beyond the dimension have an empty scalar correction. -/
example : binomialHarmonicUpperTargetCorrection 2 3 = 0 := by
  norm_num [binomialHarmonicUpperTargetCorrection]

/-- The bound applies to a concrete odd dimension without a rounding premise. -/
example : 0 ≤ binomialHarmonicUpperTargetCorrection 3 2 ∧
    binomialHarmonicUpperTargetCorrection 3 2 ≤ harmonicReal 3 *
      Real.exp (-2 * ((2 : ℝ) - (3 : ℝ) / 2) ^ 2 / (3 : ℝ)) := by
  exact binomialHarmonicUpperTargetCorrection_bounds 3 2 (by norm_num) (by norm_num)

/-- The explicit normalizer equals the cardinality of the actual search space. -/
example (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-- A two-bit target needs the positive correction: the resulting actual
uniform-start upper bound is one quarter rather than a clipped negative value. -/
example : ((2 : ENNReal) ^ 2)⁻¹ * (∑ x : BitString 2,
    runtimeSup ((uniformOneBitLaw (n := 2) (by decide)).transition oneMaxReal)
      ({y : BitString 2 | 1 ≤ oneMax y} : Set (BitString 2)) x) ≤
    ENNReal.ofReal (1 / 4 : ℝ) := by
  have hp : 0 < (uniformOneBitLaw (n := 2) (by decide)).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := (uniformOneBitLaw (n := 2) (by decide)).oneMaxUnary_uniformFixedTarget_runtimeMean_le
    (by decide) hp 1 (by decide)
  norm_num [uniformOneBitLaw_oneBitMass, binomialHarmonicUpperTargetCorrection,
    harmonicReal, harmonic, Finset.sum_range_succ, Finset.sum_Icc_succ_top] at h ⊢
  exact h

/-- The uniform bound includes initialization already at the target. -/
example : ((2 : ENNReal) ^ 1)⁻¹ * (∑ x : BitString 1,
    runtimeSup ((uniformOneBitLaw (n := 1) (by decide)).transition oneMaxReal)
      ({y : BitString 1 | 0 ≤ oneMax y} : Set (BitString 1)) x) ≤
    ENNReal.ofReal (0 : ℝ) := by
  have hp : 0 < (uniformOneBitLaw (n := 1) (by decide)).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := (uniformOneBitLaw (n := 1) (by decide)).oneMaxUnary_uniformFixedTarget_runtimeMean_le
    (by decide) hp 0 (by decide)
  norm_num [uniformOneBitLaw_oneBitMass, binomialHarmonicUpperTargetCorrection,
    harmonicReal, harmonic, Finset.sum_range_succ, Finset.sum_Icc_succ_top] at h ⊢
  exact h

/-- A proper, nontrivial target satisfies the source range at dimension 256. -/
private theorem p07_sourceRange_256_255 :
    (256 : ℝ) / 2 + 2 * Real.sqrt ((256 : ℝ) * Real.log (256 : ℝ)) ≤ (255 : ℝ) := by
  have hlog : Real.log (256 : ℝ) ≤ 8 := by
    have hp : Real.log (256 : ℝ) = 8 * Real.log (2 : ℝ) := by
      have h := Real.log_pow (2 : ℝ) 8
      norm_num at h
      exact h
    calc
      Real.log (256 : ℝ) = 8 * Real.log (2 : ℝ) := hp
      _ ≤ 8 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        nlinarith
  have hsqrt : Real.sqrt ((256 : ℝ) * Real.log (256 : ℝ)) ≤ 48 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 48)).2
    nlinarith
  nlinarith

/-- The finite scaled bound applies at a proper source target. -/
example : 0 ≤ (256 : ℝ) * binomialHarmonicUpperTargetCorrection 256 255 ∧
    (256 : ℝ) * binomialHarmonicUpperTargetCorrection 256 255 ≤ 1 / (256 : ℝ) ^ 6 :=
  binomialHarmonicUpperTargetCorrection_scaled_bound 256 255 (by decide) p07_sourceRange_256_255

/-- Proper targets remain feasible beyond every asymptotic cutoff. -/
private theorem p07_sourceProperTarget_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 2 +
      2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) ∧ n - 1 < n := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (0 : ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) < (1 / 64 : ℝ) :=
    hlog.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hsmall] with n hn hsmall
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnFour : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogBound : Real.log (n : ℝ) ≤ (n : ℝ) / 64 := by
    have h := (div_lt_iff₀ hnR).1 hsmall
    linarith
  have hsqrt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 8 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ (n : ℝ) / 8)).2
    have h := mul_le_mul_of_nonneg_left hlogBound hnR.le
    nlinarith
  constructor
  · rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    nlinarith
  · omega

/-- The vanishing theorem applies to proper targets, not merely empty tails. -/
example : Filter.Tendsto
    (fun n : ℕ => (n : ℝ) * binomialHarmonicUpperTargetCorrection n (n - 1))
    Filter.atTop (nhds (0 : ℝ)) :=
  binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero (fun n => n - 1)
    (p07_sourceProperTarget_eventually.mono (fun _ h => h.1))

/-- The eventual sharp theorem has actual one-bit-law/proper-target instances
beyond its cutoff; its target and positive-singleton premises are satisfiable. -/
example : ∃ m : ℕ, ∃ hn : 0 < 2 * m, 2 * m - 1 < 2 * m ∧
    ((2 : ENNReal) ^ (2 * m))⁻¹ * (∑ x : BitString (2 * m),
      runtimeSup ((uniformOneBitLaw hn).transition oneMaxReal)
        ({y : BitString (2 * m) | 2 * m - 1 ≤ oneMax y} : Set (BitString (2 * m))) x) ≤
      ENNReal.ofReal (((2 * m : ℕ) : ℝ) /
        (uniformOneBitLaw hn).oneBitMass * (harmonicReal m - harmonicReal (2 * m - (2 * m - 1)) -
          (1 / 2 - (1 / 4 : ℝ)) / ((2 * m : ℕ) : ℝ))) := by
  obtain ⟨M, hM⟩ := oneMaxUnary_uniformFixedTarget_even_eventual_upper (1 / 4) (by norm_num)
  have hDouble : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop := by
    apply tendsto_atTop_mono' Filter.atTop
      (Filter.Eventually.of_forall (fun m : ℕ => (show m ≤ 2 * m by omega))) tendsto_id
  obtain ⟨m, hmM, hmOne, hs⟩ :=
    ((Filter.eventually_ge_atTop M).and
      ((Filter.eventually_ge_atTop (1 : ℕ)).and
        (hDouble.eventually p07_sourceProperTarget_eventually))).exists
  have hn : 0 < 2 * m := by omega
  refine ⟨m, hn, hs.2, ?_⟩
  apply hM m hmM (uniformOneBitLaw hn) ?_ (2 * m - 1) (Nat.sub_le _ _) hs.1
  rw [uniformOneBitLaw_oneBitMass]
  norm_num

/-- Odd dimensions and proper targets occur beyond the new bound's cutoff. -/
example : ∃ m : ℕ, ∃ hn : 0 < 2 * m + 1,
    2 * m < 2 * m + 1 ∧
    (1 : ENNReal) + ((2 : ENNReal) ^ (2 * m + 1))⁻¹ *
      (∑ x : BitString (2 * m + 1),
        runtimeSup ((uniformOneBitLaw hn).transition oneMaxReal)
          ({y | 2 * m ≤ oneMax y} : Set (BitString (2 * m + 1))) x) ≤
      (1 : ENNReal) + ENNReal.ofReal
        ((((2 * m + 1 : ℕ) : ℝ) / (uniformOneBitLaw hn).oneBitMass) *
          ((harmonicReal ((2 * m + 1) / 2) + harmonicReal ((2 * m + 1 + 1) / 2)) / 2 -
            harmonicReal (2 * m + 1 - 2 * m) -
              (1 / 2 - (1 / 4 : ℝ)) / ((2 * m + 1 : ℕ) : ℝ))) := by
  obtain ⟨N, hN⟩ :=
    oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper (1 / 4) (by norm_num)
  have hOdd : Filter.Tendsto (fun m : ℕ => 2 * m + 1) Filter.atTop Filter.atTop := by
    apply tendsto_atTop_mono' Filter.atTop
      (Filter.Eventually.of_forall (fun m : ℕ => (show m ≤ 2 * m + 1 by omega))) tendsto_id
  obtain ⟨m, hmN, hs⟩ :=
    ((hOdd.eventually (Filter.eventually_ge_atTop N)).and
      (hOdd.eventually p07_sourceProperTarget_eventually)).exists
  have hn : 0 < 2 * m + 1 := by omega
  have hsource : ((2 * m + 1 : ℕ) : ℝ) / 2 +
      2 * Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ)) ≤
        ((2 * m : ℕ) : ℝ) := by
    simpa only [Nat.add_sub_cancel_right] using hs.1
  refine ⟨m, hn, by omega, ?_⟩
  apply hN (2 * m + 1) hmN (uniformOneBitLaw hn) ?_ (2 * m) (by omega) hsource
  rw [uniformOneBitLaw_oneBitMass]
  norm_num

open scoped Classical

/-- A genuine multi-bit mutation law has the expected first-zero hazard. -/
example : finiteEventMass
    ((independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal
      (allZeros 2)) (fun y => leadingOnes y ≠ 0) = 1 / 2 := by
  have h := leadingOnes_exactLevel_exitMass_eq
    (independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num))
    (allZeros 2) (0 : Fin 2) (leadingOnes_allZeros 2)
  rw [independentBitLaw_lowestMaskEvent_mass] at h
  exact h.trans (by norm_num)

/-- Dimension-one RLS exits with probability one; the geometric endpoint is included. -/
example : finiteLevelSurvival ((uniformOneBitLaw (n := 1) (by decide)).transition leadingOnesReal)
    ({y : BitString 1 | leadingOnes y = 0} : Set (BitString 1)) 1 (allZeros 1) = 0 := by
  have h := leadingOnes_finiteLevelSurvival_eq_pow (uniformOneBitLaw (n := 1) (by decide))
    (0 : Fin 1) 1 (allZeros 1) (leadingOnes_allZeros 1)
  rw [uniformOneBitLaw_lowestMaskEvent_mass] at h
  norm_num at h
  exact h

/-- Positive singleton probability discharges actual boundary finiteness. -/
example : runtimeSup
    ((independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
    (potentialTarget (leadingOnesBoundaryPotential (1 : Fin 2))) (allZeros 2) ≠ ⊤ := by
  apply leadingOnes_boundary_runtimeSup_ne_top
  rw [independentBitLaw_oneBitMass]
  norm_num

/-- The genuine eventual half-entry law applies beyond the trivial initial boundary. -/
example : (∑' t : ℕ, ENNReal.ofReal (((Fintype.card (BitString 2) : ℝ)⁻¹) *
    (∑ h : LeadingOnesFiniteHistory 2 t, if leadingOnesFirstCrossingExact (1 : Fin 2) h then
      finiteTrajectoryWeight
        ((independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
        t h.1 h.2 else 0))) = ENNReal.ofReal (1 / 2 : ℝ) := by
  apply leadingOnes_uniformEventualExactEntry_eq_half
  rw [independentBitLaw_oneBitMass]
  norm_num

/-- The convolution concerns actual absolute-time occupation in a nontrivial dimension. -/
example : transitionTrajectoryMeasure
    ((uniformOneBitLaw (n := 2) (by decide)).transition leadingOnesReal)
    ((uniformOneBitLaw (n := 2) (by decide)).transition_stochastic leadingOnesReal)
    (allZeros 2) (leadingOnesScoreLevelAtTimeSet (allZeros 2) (1 : Fin 2) 2) =
    ∑ s ∈ Finset.range 3, transitionTrajectoryMeasure
      ((uniformOneBitLaw (n := 2) (by decide)).transition leadingOnesReal)
      ((uniformOneBitLaw (n := 2) (by decide)).transition_stochastic leadingOnesReal)
      (allZeros 2) (leadingOnesTrajectoryFirstCrossingExactSet (1 : Fin 2) (allZeros 2) s) *
      (ENNReal.ofReal (1 - (uniformOneBitLaw (n := 2) (by decide)).maskEventMass
        (lowestMaskEvent (1 : Fin 2)))) ^ (2 - s) :=
  leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution
    (uniformOneBitLaw (n := 2) (by decide)) (allZeros 2) (1 : Fin 2) 2

/-- Actual uniform expected occupation includes the probability-one exit endpoint. -/
example : ((Fintype.card (BitString 1) : ENNReal)⁻¹) * (∑ x : BitString 1, ∑' t : ℕ,
    transitionTrajectoryMeasure
      ((uniformOneBitLaw (n := 1) (by decide)).transition leadingOnesReal)
      ((uniformOneBitLaw (n := 1) (by decide)).transition_stochastic leadingOnesReal) x
      (leadingOnesScoreLevelAtTimeSet x (0 : Fin 1) t)) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hp : 0 < (uniformOneBitLaw (n := 1) (by decide)).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := leadingOnes_uniformExactLevelOccupationTotal_eq
    (uniformOneBitLaw (n := 1) (by decide)) hp (0 : Fin 1)
  rw [uniformOneBitLaw_lowestMaskEvent_mass] at h
  exact h.trans (by norm_num)

/-- A genuine multibit law has actual expected level-one occupation two. -/
example : ((Fintype.card (BitString 2) : ENNReal)⁻¹) * (∑ x : BitString 2, ∑' t : ℕ,
    transitionTrajectoryMeasure
      ((independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      ((independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).transition_stochastic leadingOnesReal)
      x (leadingOnesScoreLevelAtTimeSet x (1 : Fin 2) t)) = ENNReal.ofReal (2 : ℝ) := by
  have hp : 0 < (independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)).oneBitMass := by
    rw [independentBitLaw_oneBitMass]
    norm_num
  have h := leadingOnes_uniformExactLevelOccupationTotal_eq
    (independentBitLaw (n := 2) (1 / 2) (by norm_num) (by norm_num)) hp (1 : Fin 2)
  rw [independentBitLaw_lowestMaskEvent_mass] at h
  exact h.trans (by norm_num)

/-- The universal target in dimension zero needs no positive progress mass. -/
example : ((Fintype.card (BitString 0) : ENNReal)⁻¹) *
    (∑ x : BitString 0, runtimeSup
      ((independentBitLaw (n := 0) 0 (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 0 ≤ leadingOnes y} x) = 0 := by
  simpa using leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (independentBitLaw (n := 0) 0 (by norm_num) (by norm_num)) 0 (by decide) (Or.inl rfl)

/-- Probability-one exit gives the actual uniform optimum runtime one half. -/
example : ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
    (∑ x : BitString 1, runtimeSup
      ((uniformOneBitLaw (n := 1) (by decide)).transition leadingOnesReal)
      {y | 1 ≤ leadingOnes y} x) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hp : 0 < (uniformOneBitLaw (n := 1) (by decide)).oneBitMass := by
    rw [uniformOneBitLaw_oneBitMass]
    norm_num
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (uniformOneBitLaw (n := 1) (by decide)) 1 (by decide) (Or.inr hp)
  simp_rw [uniformOneBitLaw_lowestMaskEvent_mass] at h
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- A proper intermediate target retains genuine multibit mutations. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((independentBitLaw (n := 3) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (3 : ℝ) := by
  have hp : 0 < (independentBitLaw (n := 3) (1 / 2) (by norm_num) (by norm_num)).oneBitMass := by
    rw [independentBitLaw_oneBitMass]
    norm_num
  have h := leadingOnes_unary_uniformFixedTarget_runtimeMean_eq
    (independentBitLaw (n := 3) (1 / 2) (by norm_num) (by norm_num)) 2 (by decide) (Or.inr hp)
  simp_rw [independentBitLaw_lowestMaskEvent_mass] at h
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- Resampling assigns no mass to an empty mutation. -/
example : (resamplingBitLaw (n := 2) (by decide) (1 / 2)
    (by norm_num) (by norm_num)).weight ∅ = 0 := by
  simp [resamplingBitLaw]

/-- In dimension one all resampled mutations flip the unique bit. -/
example : (resamplingBitLaw (n := 1) (by decide) (1 / 3)
    (by norm_num) (by norm_num)).oneBitMass = 1 := by
  rw [resamplingBitLaw_oneBitMass]
  norm_num

/-- A noninitial hazard tests the direction of the source normalizer. -/
example : (resamplingBitLaw (n := 2) (by decide) (1 / 2)
    (by norm_num) (by norm_num)).maskEventMass (lowestMaskEvent (1 : Fin 2)) = 1 / 3 := by
  rw [resamplingBitLaw_lowestMaskEvent_mass]
  norm_num

/-- The actual full-target uniform mean retains resampling multibit draws. -/
example : ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
    (∑ x : BitString 2, runtimeSup
      ((resamplingBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (9 / 4 : ℝ) := by
  have h := resamplingBitLaw_uniformFixedTarget_runtimeMean_eq (n := 2)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- A proper target in dimension three exercises truncation and normalization. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((resamplingBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (21 / 8 : ℝ) := by
  have h := resamplingBitLaw_uniformFixedTarget_runtimeMean_eq (n := 3)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- The zero target is immediate even for the conditioned operator. -/
example : ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
    (∑ x : BitString 1, runtimeSup
      ((resamplingBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 0 ≤ leadingOnes y} x) = 0 := by
  simpa using resamplingBitLaw_uniformFixedTarget_runtimeMean_eq (n := 1)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 0 (by decide)

/-- Shifting removes empty draws, increases singleton weights, and retains multibit weights. -/
example : let law := shiftedBitLaw (n := 2) (by decide) (1 / 2) (by norm_num) (by norm_num)
    law.weight ∅ = 0 ∧ law.weight {0} = 3 / 8 ∧ law.weight {0, 1} = 1 / 4 := by
  norm_num [shiftedBitLaw, resamplingBitLaw, uniformOneBitLaw, mutationMaskWeight]

/-- Total singleton mass includes the entire former empty-draw mass. -/
example : (shiftedBitLaw (n := 2) (by decide) (1 / 2) (by norm_num) (by norm_num)).oneBitMass = 3 / 4 := by
  rw [shiftedBitLaw_oneBitMass]
  norm_num

/-- Both level hazards differ from ordinary and resampling bit mutation. -/
example : let law := shiftedBitLaw (n := 2) (by decide) (1 / 2) (by norm_num) (by norm_num)
    law.maskEventMass (lowestMaskEvent (0 : Fin 2)) = 5 / 8 ∧
      law.maskEventMass (lowestMaskEvent (1 : Fin 2)) = 3 / 8 := by
  constructor <;> rw [shiftedBitLaw_lowestMaskEvent_mass] <;> norm_num

/-- Exact full-target runtime tests both shifted level contributions. -/
example : ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
    (∑ x : BitString 2, runtimeSup
      ((shiftedBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (32 / 15 : ℝ) := by
  have h := shiftedBitLaw_uniformFixedTarget_runtimeMean_eq (n := 2)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- The dimension-one shifted law has probability-one exit. -/
example : ((Fintype.card (BitString 1) : ENNReal)⁻¹) *
    (∑ x : BitString 1, runtimeSup
      ((shiftedBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 1 ≤ leadingOnes y} x) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := shiftedBitLaw_uniformFixedTarget_runtimeMean_eq (n := 1)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 1 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- A proper target in dimension three keeps the full shifted operator. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((shiftedBitLaw (by decide) (1 / 2) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (240 / 91 : ℝ) := by
  have h := shiftedBitLaw_uniformFixedTarget_runtimeMean_eq (n := 3)
    (by decide) (1 / 2) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ])

/-- Fast normalization uses the same support as strength sampling. -/
example : fastBitNormalizer 4 2 = (5 / 4 : ℝ) := by
  norm_num [fastBitNormalizer, Finset.sum_Icc_succ_top]

/-- Odd dimensions use floor-half support, with no rounding-up atom. -/
example : (fastBitLaw (n := 3) (by decide) 2).maskEventMass
    (lowestMaskEvent (1 : Fin 3)) = (2 / 9 : ℝ) := by
  rw [fastBitLaw_lowestMaskEvent_mass]
  norm_num [fastBitNormalizer, Finset.sum_Icc_succ_top]

/-- Multiple mixture atoms contribute to the noninitial hazard. -/
example : (fastBitLaw (n := 4) (by decide) 2).maskEventMass
    (lowestMaskEvent (1 : Fin 4)) = (1 / 5 : ℝ) := by
  rw [fastBitLaw_lowestMaskEvent_mass]
  norm_num [fastBitNormalizer, Finset.sum_Icc_succ_top]

/-- Actual mean3 at n2 distinguishes the corrected source normalizer. -/
example : ((Fintype.card (BitString 2) : ENNReal)⁻¹) *
    (∑ x : BitString 2, runtimeSup
      ((fastBitLaw (by decide) 2).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (3 : ℝ) := by
  have h := fastBitLaw_uniformFixedTarget_runtimeMean_eq (n := 2)
    (by decide) 2 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ, fastBitNormalizer, Finset.sum_Icc_succ_top])

/-- A proper target retains both support atoms in dimension four. -/
example : ((Fintype.card (BitString 4) : ENNReal)⁻¹) *
    (∑ x : BitString 4, runtimeSup
      ((fastBitLaw (by decide) 2).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (25 / 6 : ℝ) := by
  have h := fastBitLaw_uniformFixedTarget_runtimeMean_eq (n := 4)
    (by decide) 2 2 (by decide)
  exact h.trans (by norm_num [Fin.sum_univ_succ, fastBitNormalizer, Finset.sum_Icc_succ_top])

/-- Zero-target semantics are preserved for an exponent outside the source range. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((fastBitLaw (by decide) 0).transition leadingOnesReal)
      {y | 0 ≤ leadingOnes y} x) = 0 := by
  have h := fastBitLaw_uniformFixedTarget_runtimeMean_eq (n := 3)
    (by decide) 0 0 (by decide)
  exact h.trans (by simp)

/-- Positive singleton mass is established at a genuinely mixed support. -/
example : 0 < (fastBitLaw (n := 4) (by decide) 2).oneBitMass :=
  fastBitLaw_oneBitMass_pos (by decide) 2

/-- RLS source scalar form at a proper target. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup ((uniformOneBitLaw (by decide)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (3 : ℝ) := by
  have h := leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm (n := 3)
    (by decide) 2 (by decide)
  exact h.trans (by norm_num)

/-- The negative integer exponent is indispensable at a nontrivial target. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup (onePlusOneTransition (1 / 3) leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (15 / 4 : ℝ) := by
  have h := leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm (n := 3)
    (1 / 3) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num)

/-- Resampling retains the dimension-dependent nonempty-draw factor. -/
example : ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((resamplingBitLaw (by decide) (1 / 3) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (95 / 36 : ℝ) := by
  have h := resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm (n := 3)
    (by decide) (1 / 3) (by norm_num) (by norm_num) 2 (by decide)
  exact h.trans (by norm_num)

/-- Zero dimension and target impose no impossible singleton hypothesis. -/
example : ((Fintype.card (BitString 0) : ENNReal)⁻¹) *
    (∑ x : BitString 0, runtimeSup (onePlusOneTransition (1 / 2) leadingOnesReal)
      {y | 0 ≤ leadingOnes y} x) = 0 := by
  have h := leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm (n := 0)
    (1 / 2) (by norm_num) (by norm_num) 0 (by decide)
  exact h.trans (by norm_num)

/-- Counting the initial query adds one to the resampling mutation mean. -/
example : (1 : ENNReal) + ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup
      ((resamplingBitLaw (by decide) (1 / 3) (by norm_num) (by norm_num)).transition leadingOnesReal)
      {y | 2 ≤ leadingOnes y} x) = ENNReal.ofReal (131 / 36 : ℝ) := by
  have h := resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm (n := 3)
    (by decide) (1 / 3) (by norm_num) (by norm_num) 2 (by decide)
  have hm := h.trans (show ENNReal.ofReal
      (((((1 - (1 / 3 : ℝ)) ^ (1 - (2 : ℤ))) - (1 - 1 / 3)) /
        (2 * (1 / 3) ^ 2)) * (1 - (1 - 1 / 3) ^ 3)) =
      ENNReal.ofReal (95 / 36 : ℝ) by norm_num)
  rw [hm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The initialization query is counted even when the target is already met. -/
example : (1 : ENNReal) + ((Fintype.card (BitString 3) : ENNReal)⁻¹) *
    (∑ x : BitString 3, runtimeSup (onePlusOneTransition (1 / 2) leadingOnesReal)
      {y | 0 ≤ leadingOnes y} x) = 1 := by
  rw [leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm (1 / 2)
    (by norm_num) (by norm_num) 0 (by decide)]
  norm_num

/-- Actual joint shell: two beneficial and one detrimental flip, not a marginal. -/
example : (∑ M : MutationMask 4, mutationMaskWeight (1 / 3) M *
    (if (({0, 1} : MutationMask 4) ∩ M).card = 2 ∧
      (({0, 1} : MutationMask 4)ᶜ ∩ M).card = 1 then (1 : ℝ) else 0)) = 4 / 81 := by
  have h := independentBitMask_jointCard_sum (1 / 3) ({0, 1} : MutationMask 4)
    (fun u v => if u = 2 ∧ v = 1 then (1 : ℝ) else 0)
  exact h.trans (by norm_num [Finset.card_compl, Finset.sum_range_succ])

/-- A mixed count moment checks both blocks of the actual law jointly. -/
example : (∑ M : MutationMask 4, mutationMaskWeight (1 / 3) M *
    (((( {0, 1} : MutationMask 4) ∩ M).card : ℝ) *
      ((({0, 1} : MutationMask 4)ᶜ ∩ M).card : ℝ))) = 4 / 9 := by
  have h := independentBitMask_jointCard_sum (1 / 3) ({0, 1} : MutationMask 4)
    (fun u v => (u : ℝ) * (v : ℝ))
  exact h.trans (by norm_num [Finset.card_compl, Finset.sum_range_succ])

/-- Probability-one mutation retains the complete detrimental block. -/
example : (∑ M : MutationMask 3, mutationMaskWeight 1 M *
    (((( {0} : MutationMask 3) ∩ M).card : ℝ) +
      2 * ((({0} : MutationMask 3)ᶜ ∩ M).card : ℝ))) = 5 := by
  have h := independentBitMask_jointCard_sum 1 ({0} : MutationMask 3)
    (fun u v => (u : ℝ) + 2 * (v : ℝ))
  exact h.trans (by norm_num [Finset.card_compl, Finset.sum_range_succ])

/-- Dimension zero keeps the unique empty mask and joint counts zero. -/
example : (∑ M : MutationMask 0, mutationMaskWeight (1 / 2) M *
    (if ((∅ : MutationMask 0) ∩ M).card = 0 ∧
      ((∅ : MutationMask 0)ᶜ ∩ M).card = 0 then (1 : ℝ) else 0)) = 1 := by
  have h := independentBitMask_jointCard_sum (1 / 2) (∅ : MutationMask 0)
    (fun u v => if u = 0 ∧ v = 0 then (1 : ℝ) else 0)
  exact h.trans (by norm_num [Finset.card_compl, Finset.sum_range_succ])

/-- A one-count parent exercises rejection of detrimental raw offspring. -/
example : let x : BitString 2 := mutateWithMask (allZeros 2) ({0} : MutationMask 2)
  0 ≤ (∑ y : BitString 2, onePlusOneTransition (1 / 2)
      (fun z : BitString 2 => -(oneCount z : ℝ)) x y *
      (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ∧
  (∑ y : BitString 2, onePlusOneTransition (1 / 2)
      (fun z : BitString 2 => -(oneCount z : ℝ)) x y *
      (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ≤ 3 / 4 := by
  let x : BitString 2 := mutateWithMask (allZeros 2) ({0} : MutationMask 2)
  have hx : oneCount x = 1 := by
    simpa [x] using oneCount_mutate_single_of_false (allZeros 2) (0 : Fin 2) (by rfl)
  have h := minOneMax_expectedHarmonicProgress_le (p := 1 / 2) (by norm_num) (by norm_num) x
  exact ⟨h.1, h.2.trans (by rw [hx]; norm_num)⟩

/-- The all-one parent retains actual multibit improvements in harmonic drift. -/
example : 0 ≤ (∑ y : BitString 3, onePlusOneTransition (1 / 2)
      (fun z : BitString 3 => -(oneCount z : ℝ)) (allOnes 3) y *
      (harmonicReal (oneCount (allOnes 3)) - harmonicReal (oneCount y))) ∧
  (∑ y : BitString 3, onePlusOneTransition (1 / 2)
      (fun z : BitString 3 => -(oneCount z : ℝ)) (allOnes 3) y *
      (harmonicReal (oneCount (allOnes 3)) - harmonicReal (oneCount y))) ≤ 1 := by
  have h := minOneMax_expectedHarmonicProgress_le (p := 1 / 2) (by norm_num) (by norm_num) (allOnes 3)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The last residual bit is within the actual bound's domain. -/
example : (∑ y : BitString 1, onePlusOneTransition (1 / 4)
      (fun z : BitString 1 => -(oneCount z : ℝ)) (allOnes 1) y *
      (harmonicReal (oneCount (allOnes 1)) - harmonicReal (oneCount y))) ≤ 1 / 3 := by
  have h := minOneMax_expectedHarmonicProgress_le (p := 1 / 4) (by norm_num) (by norm_num) (allOnes 1)
  exact h.2.trans (by norm_num)

/-- Dimension zero is included without an impossible positive-count premise. -/
example : (∑ y : BitString 0, onePlusOneTransition (1 / 2)
      (fun z : BitString 0 => -(oneCount z : ℝ)) (allZeros 0) y *
      (harmonicReal (oneCount (allZeros 0)) - harmonicReal (oneCount y))) ≤ 1 / 2 := by
  have h := minOneMax_expectedHarmonicProgress_le (p := 1 / 2) (by norm_num) (by norm_num) (allZeros 0)
  exact h.2.trans (by norm_num)

/-- The exact source ceiling admits every actual count through32 at a
concrete standard rate; this exercises genuine multibit parents. -/
example (x : BitString 256) (hx : oneCount x ≤ 32) :
    (∑ y : BitString 256, onePlusOneTransition (1 / 256)
      (fun z : BitString 256 => -(oneCount z : ℝ)) x y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ≤
      (1 / 256 : ℝ) * (1 - 1 / 256) ^ (256 - 1) *
        (1 + 18 / (5 * (1 - 1 / 256) ^ 2 * Real.log (256 : ℝ))) := by
  have hlogid : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 8
    norm_num at hh
    exact hh
  have hlow : 4 < Real.log (256 : ℝ) := by
    rw [hlogid]
    linarith [Real.log_two_gt_d9]
  have hupp : Real.log (256 : ℝ) < 8 := by
    rw [hlogid]
    linarith [Real.log_two_lt_d9]
  have hdelta : 18 / (5 * (1 - (1 / 256 : ℝ)) ^ 2 * Real.log (256 : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hlow]
  have hm : (32 : ℝ) ≤ min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256)) := by
    apply le_min
    · apply (le_div_iff₀ (by linarith : 0 < Real.log (256 : ℝ))).2
      linarith
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hupp]
  have hceil : ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ ≤ 224 :=
    Nat.ceil_le.mpr (by norm_num only [Nat.cast_ofNat]; linarith only [hm])
  have hInt : oneCount x ≤ (256 : ℕ) - ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ := by omega
  apply minOneMax_source_harmonicDrift_le (by norm_num) (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith only [hlow]) hdelta x
  simpa only [Nat.cast_ofNat, show (1 / 256 : ℝ) ^ 2 * 256 = 1 / 256 by norm_num] using hInt

/-- A literal last-bit parent satisfies the nontrivial exact source bound. -/
example : let x : BitString 256 := mutateWithMask (allZeros 256) ({0} : MutationMask 256)
    (∑ y : BitString 256, onePlusOneTransition (1 / 256)
      (fun z : BitString 256 => -(oneCount z : ℝ)) x y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ≤
      (1 / 256 : ℝ) * (1 - 1 / 256) ^ (256 - 1) *
        (1 + 18 / (5 * (1 - 1 / 256) ^ 2 * Real.log (256 : ℝ))) := by
  let x : BitString 256 := mutateWithMask (allZeros 256) ({0} : MutationMask 256)
  have hx : oneCount x = 1 := by
    simpa [x] using oneCount_mutate_single_of_false (allZeros 256) (0 : Fin 256) (by rfl)
  have hlog : 4 < Real.log (256 : ℝ) := by
    have hh := Real.log_pow (2 : ℝ) 8
    norm_num at hh
    rw [hh]
    linarith [Real.log_two_gt_d9]
  have hlog8 : Real.log (256 : ℝ) < 8 := by
    have hh := Real.log_pow (2 : ℝ) 8
    norm_num at hh
    rw [hh]
    linarith [Real.log_two_lt_d9]
  have hm : (1 : ℝ) ≤ min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256)) := by
    apply le_min
    · apply (le_div_iff₀ (by linarith : 0 < Real.log (256 : ℝ))).2
      linarith
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hlog8]
  have hc : ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ ≤ 255 :=
    Nat.ceil_le.mpr (by norm_num only [Nat.cast_ofNat]; linarith only [hm])
  have hInt : oneCount x ≤ (256 : ℕ) - ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ := by rw [hx]; omega
  apply minOneMax_source_harmonicDrift_le (by norm_num) (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith only [hlog]) ?_ x
    (by simpa only [Nat.cast_ofNat, show (1 / 256 : ℝ) ^ 2 * 256 = 1 / 256 by norm_num] using hInt)
  apply (div_lt_iff₀ (by positivity)).2
  norm_num only [Nat.cast_ofNat] at *
  nlinarith only [hlog]


private noncomputable def p07SourceCap256 : ℕ := 256 - ⌈(256 : ℝ) -
  min ((256 : ℝ) / Real.log 256) (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊

private theorem p07Capped256_parameters : 0 < Real.log (256 : ℝ) ∧
    18 / (5 * (1 - (1 / 256 : ℝ)) ^ 2 * Real.log 256) < 1 ∧
    32 ≤ p07SourceCap256 ∧ p07SourceCap256 < 256 := by
  have hid : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 8
    norm_num at hh
    exact hh
  have hlo : 4 < Real.log (256 : ℝ) := by rw [hid]; linarith [Real.log_two_gt_d9]
  have hhi : Real.log (256 : ℝ) < 8 := by rw [hid]; linarith [Real.log_two_lt_d9]
  have hm : (32 : ℝ) ≤ min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256)) := by
    apply le_min
    · apply (le_div_iff₀ (by linarith : 0 < Real.log (256 : ℝ))).2
      linarith
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hhi]
  have hc : ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ ≤ 224 :=
    Nat.ceil_le.mpr (by norm_num only [Nat.cast_ofNat]; linarith only [hm])
  have hmN : min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256)) < 256 :=
    (min_le_left _ _).trans_lt (div_lt_self (by norm_num) (by linarith))
  have hcpos : 0 < ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hlo]
  · dsimp only [p07SourceCap256]; omega
  · dsimp only [p07SourceCap256]; omega

/-- A parent strictly above the cap is covered for the actual optimum target. -/
example : p07SourceCap256 < 256 ∧
    (∑ y : BitString 256, onePlusOneTransition (1 / 256)
      (fun z : BitString 256 => -(oneCount z : ℝ)) (allOnes 256) y *
      ((harmonicReal (min (oneCount (allOnes 256)) p07SourceCap256) - harmonicReal (min (oneCount (allOnes 256)) 0)) -
        (harmonicReal (min (oneCount y) p07SourceCap256) - harmonicReal (min (oneCount y) 0)))) ≤
      (1 / 256 : ℝ) * (1 - 1 / 256) ^ (256 - 1) *
        (1 + 18 / (5 * (1 - 1 / 256) ^ 2 * Real.log 256)) := by
  obtain ⟨hl, hd, _h32, ha⟩ := p07Capped256_parameters
  refine ⟨ha, ?_⟩
  exact minOneMax_source_cappedHarmonicDrift_le (n := 256) (p := 1 / 256)
    (by norm_num) (by norm_num) hl hd 0 (Nat.zero_le _) (allOnes 256)

/-- A positive finite target retains overshoots below its residual count. -/
example : (∑ y : BitString 256, onePlusOneTransition (1 / 256)
      (fun z : BitString 256 => -(oneCount z : ℝ)) (allOnes 256) y *
      ((harmonicReal (min (oneCount (allOnes 256)) p07SourceCap256) - harmonicReal (min (oneCount (allOnes 256)) 8)) -
        (harmonicReal (min (oneCount y) p07SourceCap256) - harmonicReal (min (oneCount y) 8)))) ≤
      (1 / 256 : ℝ) * (1 - 1 / 256) ^ (256 - 1) *
        (1 + 18 / (5 * (1 - 1 / 256) ^ 2 * Real.log 256)) := by
  obtain ⟨hl, hd, h32, _ha⟩ := p07Capped256_parameters
  apply minOneMax_source_cappedHarmonicDrift_le (n := 256) (p := 1 / 256)
    (by norm_num) (by norm_num) hl hd 8 ?_ (allOnes 256)
  change 8 ≤ p07SourceCap256
  omega

/-- The reused CDF-to-expectation result is instantiated on actual mutations. -/
example : (∑ M : MutationMask 1, mutationMaskWeight (1 / 4) M *
    (oneCount (mutateWithMask (allZeros 1) M) : ℝ)) ≤
    ∑ M : MutationMask 1, mutationMaskWeight (1 / 4) M *
      (oneCount (mutateWithMask (allOnes 1) M) : ℝ) := by
  apply finiteCount_expectation_mono_of_cdf
    (mutationMaskWeight (1 / 4)) (mutationMaskWeight (1 / 4))
    (fun M : MutationMask 1 => oneCount (mutateWithMask (allZeros 1) M))
    (fun M : MutationMask 1 => oneCount (mutateWithMask (allOnes 1) M)) 1
    (mutationMaskWeight_sum 1 (1 / 4)) (mutationMaskWeight_sum 1 (1 / 4))
    (fun _ => oneCount_le _) (fun _ => oneCount_le _)
  · intro j
    exact independentBitMutation_oneCount_cdf_antitone (by norm_num) (by norm_num)
      (allZeros 1) (allOnes 1) (by norm_num) j
  · intro a b hab
    exact_mod_cast hab


private noncomputable def p07SourceCap39 : ℕ := 39 - ⌈(39 : ℝ) - min ((39 : ℝ) / Real.log 39)
  (1 / ((1 / 10000 : ℝ) ^ 2 * 39 * Real.log 39))⌉₊

/-- The finite result covers a genuine above-quartile source cap. -/
example : (39 : ℝ) / 4 < (p07SourceCap39 : ℝ) ∧
    (18 / (5 * (1 - (1 / 10000 : ℝ)) ^ 2 * Real.log 39)) < 1 ∧
    (∑ x : BitString 39, if oneCount x < p07SourceCap39 then (1 : ℝ) else 0) /
      (Fintype.card (BitString 39) : ℝ) ≤
        (18 / (5 * (1 - (1 / 10000 : ℝ)) ^ 2 * Real.log 39)) ^ 2 := by
  have hidlo : Real.log (75 / 2 : ℝ) = Real.log 3 + 2 * Real.log 5 - Real.log 2 := by
    rw [show (75 / 2 : ℝ) = 3 * 5 ^ 2 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hidhi : Real.log (40 : ℝ) = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlo : (181 / 50 : ℝ) < Real.log 39 := by
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 75 / 2) (by norm_num : (75 / 2 : ℝ) ≤ 39)
    rw [hidlo] at hm
    linarith [Real.log_three_gt_d9, Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hhi : Real.log (39 : ℝ) < 37 / 10 := by
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 39) (by norm_num : (39 : ℝ) ≤ 40)
    rw [hidhi] at hm
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog : 0 < Real.log (39 : ℝ) := by linarith
  have hd : 18 / (5 * (1 - (1 / 10000 : ℝ)) ^ 2 * Real.log 39) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hlo]
  have hm : (10 : ℝ) ≤ min ((39 : ℝ) / Real.log 39)
      (1 / ((1 / 10000 : ℝ) ^ 2 * 39 * Real.log 39)) := by
    apply le_min
    · apply (le_div_iff₀ hlog).2
      linarith
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith only [hhi]
  have hc : ⌈(39 : ℝ) - min ((39 : ℝ) / Real.log 39)
      (1 / ((1 / 10000 : ℝ) ^ 2 * 39 * Real.log 39))⌉₊ ≤ 29 :=
    Nat.ceil_le.mpr (by norm_num only [Nat.cast_ofNat]; linarith only [hm])
  have ha : 10 ≤ p07SourceCap39 := by dsimp only [p07SourceCap39]; omega
  have har : (10 : ℝ) ≤ (p07SourceCap39 : ℝ) := by exact_mod_cast ha
  refine ⟨by linarith, hd, ?_⟩
  exact uniformBitString_sourceResidual_badMass_le (n := 39) (p := 1 / 10000)
    (by norm_num) (by norm_num) hlog hd

/-- The same finite error theorem covers the standard-rate source cap. -/
example : (∑ x : BitString 256, if oneCount x < p07SourceCap256 then (1 : ℝ) else 0) /
    (Fintype.card (BitString 256) : ℝ) ≤
      (18 / (5 * (1 - (1 / 256 : ℝ)) ^ 2 * Real.log 256)) ^ 2 := by
  obtain ⟨hl, hd, _ha, _hb⟩ := p07Capped256_parameters
  exact uniformBitString_sourceResidual_badMass_le (n := 256) (p := 1 / 256)
    (by norm_num) (by norm_num) hl hd


private theorem p07SourceRuntime256_parameters :
    (1 / 256 : ℝ) ≤ 1 / (Real.sqrt (256 : ℝ) * Real.log 256) ∧
    ⌈(256 : ℝ) - min ((256 : ℝ) / Real.log 256)
      (1 / ((1 / 256 : ℝ) ^ 2 * 256 * Real.log 256))⌉₊ ≤ 224 := by
  obtain ⟨hl, _hd, h32, _ha⟩ := p07Capped256_parameters
  have hs : Real.sqrt (256 : ℝ) = 16 := by norm_num
  have hid : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 8
    norm_num at hh
    exact hh
  have hhi : Real.log (256 : ℝ) < 8 := by rw [hid]; linarith [Real.log_two_lt_d9]
  constructor
  · rw [hs]
    apply (le_div_iff₀ (mul_pos (by norm_num) hl)).2
    linarith
  · dsimp only [p07SourceCap256] at h32
    omega

/-- Finite source T6 includes the actual optimum target with a positive bound. -/
example : let b : ℝ := (1 - 18 / (5 * (1 - (1 / 256 : ℝ)) ^ 2 * Real.log 256)) *
      harmonicReal p07SourceCap256 / ((1 / 256 : ℝ) * (1 - 1 / 256) ^ 255)
    0 < b ∧ ENNReal.ofReal b ≤ ((2 : ENNReal) ^ 256)⁻¹ *
      ∑ x : BitString 256, runtimeSup (onePlusOneTransition (1 / 256) oneMaxReal)
        ({y : BitString 256 | 256 ≤ oneCount y} : Set (BitString 256)) x := by
  obtain ⟨_hl, hd, h32, _ha⟩ := p07Capped256_parameters
  obtain ⟨hsrc, hell⟩ := p07SourceRuntime256_parameters
  have hH := harmonicReal_mono (show 1 ≤ p07SourceCap256 by omega)
  have h1 : harmonicReal 1 = 1 := by norm_num [harmonicReal]
  rw [h1] at hH
  dsimp only
  constructor
  · exact div_pos (mul_pos (sub_pos.mpr hd) (by linarith)) (by norm_num)
  · have h := oneMax_source_uniformFixedTarget_runtimeMean_lower (n := 256) (p := 1 / 256)
      (by norm_num) (by norm_num) (by norm_num) hsrc 256 (by omega) (by norm_num only [Nat.cast_ofNat] at hell ⊢; omega)
    simpa only [Nat.cast_ofNat, Nat.sub_self, harmonicReal_zero, sub_zero, Nat.reduceSub, p07SourceCap256] using h

/-- The finite source theorem also retains the final nonoptimal fixed target. -/
example : ENNReal.ofReal ((1 - 18 / (5 * (1 - (1 / 256 : ℝ)) ^ 2 * Real.log 256)) *
      (harmonicReal p07SourceCap256 - harmonicReal 1) / ((1 / 256 : ℝ) * (1 - 1 / 256) ^ 255)) ≤
    ((2 : ENNReal) ^ 256)⁻¹ * ∑ x : BitString 256,
      runtimeSup (onePlusOneTransition (1 / 256) oneMaxReal)
        ({y : BitString 256 | 255 ≤ oneCount y} : Set (BitString 256)) x := by
  obtain ⟨hsrc, hell⟩ := p07SourceRuntime256_parameters
  have h := oneMax_source_uniformFixedTarget_runtimeMean_lower (n := 256) (p := 1 / 256)
    (by norm_num) (by norm_num) (by norm_num) hsrc 255 (by omega) (by norm_num only [Nat.cast_ofNat] at hell ⊢; omega)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, p07SourceCap256] using h


/-- Population probability rows include mutation endpoints and dimension zero. -/
example : IsStochastic (MuPlusOne.transition (mu := 2) (n := 1) 0) ∧
    IsStochastic (MuPlusOne.transition (mu := 1) (n := 0) 1) := by
  exact ⟨MuPlusOne.transition_stochastic (by norm_num) (by norm_num) (by norm_num),
    MuPlusOne.transition_stochastic (by norm_num) (by norm_num) (by norm_num)⟩

private def p07MixedPopulation : MuPlusOne.Population 2 1 :=
  fun i => if i = 0 then allZeros 1 else allOnes 1

private theorem p07MixedPopulation_parameters : MuPlusOne.best p07MixedPopulation = 1 ∧
    MuPlusOne.bestMultiplicity p07MixedPopulation = 1 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hb : MuPlusOne.best p07MixedPopulation = 1 := by
    simp [MuPlusOne.best, hu, p07MixedPopulation]
  refine ⟨hb, ?_⟩
  have hf : Finset.univ.filter (fun i => oneCount (p07MixedPopulation i) = MuPlusOne.best p07MixedPopulation) = {1} := by
    ext i
    fin_cases i <;> simp [p07MixedPopulation, hb]
  unfold MuPlusOne.bestMultiplicity
  rw [hf]; rfl

/-- With no mutation, uniform best-parent cloning increases multiplicity with mass1/2. -/
example : (1 / 2 : ℝ) ≤ finiteEventMass (MuPlusOne.transition 0 p07MixedPopulation)
    (fun Q => MuPlusOne.best Q = 1 ∧ 2 ≤ MuPlusOne.bestMultiplicity Q) := by
  obtain ⟨hb, hj⟩ := p07MixedPopulation_parameters
  have h := MuPlusOne.cloneMass_lower (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) p07MixedPopulation (by rw [hj]; norm_num)
  simpa only [hb, hj, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_pow, mul_one, Nat.reduceAdd] using h

/-- A single zero bit at rate1 improves the actual one-parent population with mass1. -/
example : (1 : ℝ) ≤ finiteEventMass (MuPlusOne.transition 1 (fun _ : Fin 1 => allZeros 1))
    (fun Q => 0 < MuPlusOne.best Q) := by
  let P : MuPlusOne.Population 1 1 := fun _ => allZeros 1
  have hb : MuPlusOne.best P = 0 := by simp [MuPlusOne.best, P]
  have hj : MuPlusOne.bestMultiplicity P = 1 := by simp [MuPlusOne.bestMultiplicity, P, hb]
  have h := MuPlusOne.improvementMass_lower (by norm_num : 0 < 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 1) P
  simpa only [hb, hj, Nat.sub_zero, Nat.cast_one, div_one, one_mul, sub_self, Nat.sub_self, pow_zero] using h

/-- Duplicate optimal genotypes retain the actual no-best-decrease support property. -/
example : MuPlusOne.transition (1 / 4) (fun _ : Fin 2 => allOnes 1)
    (fun _ : Fin 2 => allZeros 1) = 0 := by
  apply MuPlusOne.transition_no_best_decrease
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [MuPlusOne.best, hu]

/-- Equal-fitness offspring are retained by the explicitly modeled preference rule. -/
example : MuPlusOne.replace (fun _ : Fin 1 => mutateWithMask (allZeros 2) {0})
    (mutateWithMask (allZeros 2) {1}) 0 0 = mutateWithMask (allZeros 2) {1} := by
  decide


/-- The old canonical kernel is exactly the uniform-policy instance. -/
example : MuPlusOne.policyTransition (MuPlusOne.uniformWorstParentPolicy (n := 1) (by norm_num : 0 < 2))
    (1 / 4) = MuPlusOne.transition (mu := 2) (n := 1) (1 / 4) := by rfl

private def p07ChildWorstSlot (P : MuPlusOne.Population 2 1) (child : BitString 1) : Fin 2 :=
  if oneCount (P 0) < oneCount (P 1) then 0
  else if oneCount (P 1) < oneCount (P 0) then 1
  else if child 0 then 0 else 1

private def p07ChildWorstPolicy : MuPlusOne.WorstParentPolicy 2 1 where
  weight := fun P child w => if w = p07ChildWorstSlot P child then 1 else 0
  nonneg := by intro P child w; split_ifs <;> norm_num
  sum_eq_one := by intro P child; simp
  support := by
    intro P child w hnz
    have hw : w = p07ChildWorstSlot P child := by
      by_contra hne
      exact hnz (if_neg hne)
    subst w
    intro i
    fin_cases i
    · change oneCount (P (p07ChildWorstSlot P child)) ≤ oneCount (P 0)
      dsimp only [p07ChildWorstSlot]
      split_ifs <;> omega
    · change oneCount (P (p07ChildWorstSlot P child)) ≤ oneCount (P 1)
      dsimp only [p07ChildWorstSlot]
      split_ifs <;> omega

/-- A concrete nonuniform admissible law changes its worst-slot choice with the child. -/
example : p07ChildWorstPolicy.weight (fun _ => allZeros 1) (allOnes 1) 0 = 1 ∧
    p07ChildWorstPolicy.weight (fun _ => allZeros 1) (allZeros 1) 0 = 0 := by
  simp [p07ChildWorstPolicy, p07ChildWorstSlot, allOnes, allZeros]

/-- The offspring-dependent deterministic tie policy defines a real probability row. -/
example : IsStochastic (MuPlusOne.policyTransition p07ChildWorstPolicy (1 / 4)) := by
  exact MuPlusOne.policyTransition_stochastic (by norm_num) p07ChildWorstPolicy (by norm_num) (by norm_num)

private def p07PolicyOneBest : MuPlusOne.Population 3 1 :=
  fun i => if i = 0 then allOnes 1 else allZeros 1

private def p07PolicyTwoBest : MuPlusOne.Population 3 1 :=
  fun i => if i.val < 2 then allOnes 1 else allZeros 1

private theorem p07PolicyPopulation_parameters :
    MuPlusOne.best p07PolicyOneBest = 1 ∧ MuPlusOne.bestMultiplicity p07PolicyOneBest = 1 ∧
    MuPlusOne.best p07PolicyTwoBest = 1 ∧ MuPlusOne.bestMultiplicity p07PolicyTwoBest = 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hb1 : MuPlusOne.best p07PolicyOneBest = 1 := by
    simp [MuPlusOne.best, hu, p07PolicyOneBest, h20]
  have hb2 : MuPlusOne.best p07PolicyTwoBest = 1 := by
    simp [MuPlusOne.best, hu, p07PolicyTwoBest]
  have hf1 : Finset.univ.filter (fun i => oneCount (p07PolicyOneBest i) = MuPlusOne.best p07PolicyOneBest) = {0} := by
    ext i
    fin_cases i <;> simp [p07PolicyOneBest, hb1, h20]
  have hf2 : Finset.univ.filter (fun i => oneCount (p07PolicyTwoBest i) = MuPlusOne.best p07PolicyTwoBest) = {0, 1} := by
    ext i
    fin_cases i <;> simp [p07PolicyTwoBest, hb2, Fin.ext_iff]
  refine ⟨hb1, ?_, hb2, ?_⟩
  · unfold MuPlusOne.bestMultiplicity
    rw [hf1]; simp
  · unfold MuPlusOne.bestMultiplicity
    rw [hf2]; simp

/-- Every valid policy has the clone bound when two distinct worst slots are available. -/
example (pi : MuPlusOne.WorstParentPolicy 3 1) : (1 / 3 : ℝ) ≤
    finiteEventMass (MuPlusOne.policyTransition pi 0 p07PolicyOneBest)
      (fun Q => MuPlusOne.best Q = 1 ∧ 2 ≤ MuPlusOne.bestMultiplicity Q) := by
  obtain ⟨hb, hj, _hb2, _hj2⟩ := p07PolicyPopulation_parameters
  have h := MuPlusOne.policyTransition_cloneMass_lower pi (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) p07PolicyOneBest (by rw [hj]; norm_num)
  simpa only [hb, hj, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_pow, mul_one, Nat.reduceAdd] using h

/-- The takeover invariant forbids losing a best copy on a flat best-fitness step. -/
example (pi : MuPlusOne.WorstParentPolicy 3 1) :
    MuPlusOne.policyTransition pi (1 / 4) p07PolicyTwoBest p07PolicyOneBest = 0 := by
  obtain ⟨hb1, hj1, hb2, hj2⟩ := p07PolicyPopulation_parameters
  apply MuPlusOne.policyTransition_no_flatBest_multiplicity_decrease
  · rw [hb1, hb2]
  · rw [hj1, hj2]; norm_num

/-- Duplicate zero parents improve with mass one at p1 under the child-dependent rule. -/
example : (1 : ℝ) ≤ finiteEventMass
    (MuPlusOne.policyTransition p07ChildWorstPolicy 1 (fun _ : Fin 2 => allZeros 1))
      (fun Q => 0 < MuPlusOne.best Q) := by
  let P : MuPlusOne.Population 2 1 := fun _ => allZeros 1
  have hb : MuPlusOne.best P = 0 := by simp [MuPlusOne.best, P]
  have hj : MuPlusOne.bestMultiplicity P = 2 := by simp [MuPlusOne.bestMultiplicity, P, hb]
  have h := MuPlusOne.policyTransition_improvementMass_lower p07ChildWorstPolicy
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) P
  norm_num only [hb, hj, Nat.sub_zero, Nat.cast_ofNat, Nat.cast_one, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_mul, sub_self, Nat.sub_self, pow_zero] at h
  exact h


private def p07PhasePoint : BitString 2 := mutateWithMask (allZeros 2) {0}

@[simp] private theorem p07PhasePoint_count : oneCount p07PhasePoint = 1 := by
  simpa only [p07PhasePoint, oneCount_allZeros, zero_add] using
    oneCount_mutate_single_of_false (allZeros 2) (0 : Fin 2) rfl

private def p07PhaseOneCopy : MuPlusOne.Population 2 2 :=
  fun i => if i = 0 then p07PhasePoint else allZeros 2

private def p07PhaseTwoCopies : MuPlusOne.Population 2 2 := fun _ => p07PhasePoint

private theorem p07Phase_best : MuPlusOne.best p07PhaseOneCopy = 1 ∧
    MuPlusOne.best p07PhaseTwoCopies = 1 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [MuPlusOne.best, hu, p07PhaseOneCopy, p07PhaseTwoCopies]

/-- A real two-parent takeover phase has finite cost12 from a single best copy. -/
example (pi : MuPlusOne.WorstParentPolicy 2 2) :
    runtimeSup (MuPlusOne.policyTransition pi (1 / 2))
      ({Q : MuPlusOne.Population 2 2 | 2 ≤ MuPlusOne.best Q} : Set (MuPlusOne.Population 2 2))
      p07PhaseOneCopy ≤ ENNReal.ofReal (12 : ℝ) := by
  have h := MuPlusOne.policyTransition_runtimeSup_le_phaseSum (by norm_num : 0 < 2) pi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 2 (by norm_num)
    (fun _ => 2) (by intro i hi; norm_num) p07PhaseOneCopy
  have hI : Finset.Ico 1 2 = {1} := by decide
  norm_num [p07Phase_best.1, hI] at h ⊢
  exact h

/-- The same actual bound covers a population already at its takeover cap. -/
example (pi : MuPlusOne.WorstParentPolicy 2 2) :
    runtimeSup (MuPlusOne.policyTransition pi (1 / 2))
      ({Q : MuPlusOne.Population 2 2 | 2 ≤ MuPlusOne.best Q} : Set (MuPlusOne.Population 2 2))
      p07PhaseTwoCopies ≤ ENNReal.ofReal (12 : ℝ) := by
  have h := MuPlusOne.policyTransition_runtimeSup_le_phaseSum (by norm_num : 0 < 2) pi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 2 (by norm_num)
    (fun _ => 2) (by intro i hi; norm_num) p07PhaseTwoCopies
  have hI : Finset.Ico 1 2 = {1} := by decide
  norm_num [p07Phase_best.2, hI] at h ⊢
  exact h

/-- Cap one has no takeover charge and retains the genuine geometric waiting cost. -/
example (pi : MuPlusOne.WorstParentPolicy 1 1) :
    runtimeSup (MuPlusOne.policyTransition pi (1 / 2))
      ({Q : MuPlusOne.Population 1 1 | 1 ≤ MuPlusOne.best Q} : Set (MuPlusOne.Population 1 1))
      (fun _ => allZeros 1) ≤ ENNReal.ofReal (2 : ℝ) := by
  have h := MuPlusOne.policyTransition_runtimeSup_le_phaseSum (by norm_num : 0 < 1) pi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 1 (by norm_num)
    (fun _ => 1) (by intro i hi; norm_num) (fun _ => allZeros 1)
  have hb : MuPlusOne.best (fun _ : Fin 1 => allZeros 1) = 0 := by simp [MuPlusOne.best]
  have hI : Finset.Ico 0 1 = {0} := by decide
  norm_num [hb, hI] at h ⊢
  exact h


/-- A proper source target retains its nonzero logarithmic takeover correction. -/
example : (1 : ℝ) ≤ 3 - 2 * Real.log (4 / 3 : ℝ) := by
  convert MuPlusOne.optimizedTakeover_sum_le_log (n := 4) (mu := 2) (k := 2)
    (by norm_num) (by norm_num) using 1 <;> norm_num [Finset.sum_range_succ]

/-- The literal source head branch charges all two initialization evaluations. -/
example (pi : MuPlusOne.WorstParentPolicy 2 2) :
    (2 : ENNReal) + runtimeSup (MuPlusOne.policyTransition pi (1 / 2))
      ({Q : MuPlusOne.Population 2 2 | 2 ≤ MuPlusOne.best Q} : Set (MuPlusOne.Population 2 2))
      p07PhaseOneCopy ≤ 34 := by
  have h := MuPlusOne.policyTransition_source_evaluationBound (by norm_num : 0 < 2) pi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 2 (by norm_num) (by norm_num) p07PhaseOneCopy
  norm_num at h ⊢
  exact h

/-- Population size one and optimum target exercise the source harmonic-tail branch. -/
example (pi : MuPlusOne.WorstParentPolicy 1 2) :
    (1 : ENNReal) + runtimeSup (MuPlusOne.policyTransition pi (1 / 2))
      ({Q : MuPlusOne.Population 1 2 | 2 ≤ MuPlusOne.best Q} : Set (MuPlusOne.Population 1 2))
      (fun _ => allZeros 2) ≤ 19 := by
  have h := MuPlusOne.policyTransition_source_evaluationBound (by norm_num : 0 < 1) pi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 2 (by norm_num) (by norm_num) (fun _ => allZeros 2)
  norm_num [harmonicReal, harmonic] at h ⊢
  exact h


/-- At a genuine two-bit parent the large-jump bound is the positive two-flip mass. -/
example : (∑ y : BitString 2, if 1 < 2 - oneCount y then
    onePlusOneTransition (1 / 2) (fun z : BitString 2 => -(oneCount z : ℝ))
      (allOnes 2) y else 0) ≤ 1 / 4 := by
  have h := minOneMax_largeJumpProbability_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (allOnes 2)
  norm_num at h ⊢
  exact h

/-- This large-jump event has an actual positive-weight witness, not just a formal upper bound. -/
example : 0 < mutationMaskWeight (1 / 2) (Finset.univ : MutationMask 2) ∧
    1 < 2 - oneCount (selectedAfterMask (fun z : BitString 2 => -(oneCount z : ℝ))
      (allOnes 2) Finset.univ) := by
  have hmut : mutateWithMask (allOnes 2) Finset.univ = allZeros 2 := by
    funext i
    simp [mutateWithMask, allOnes, allZeros]
  norm_num [mutationMaskWeight, selectedAfterMask, hmut, elitistSelect]

/-- A one-count parent exercises the integer half-distance boundary and rejection. -/
example : (∑ y : BitString 2, if 0 < 1 - oneCount y then
    onePlusOneTransition (1 / 3) (fun z : BitString 2 => -(oneCount z : ℝ))
      p07PhasePoint y else 0) ≤ 1 / 3 := by
  have h := minOneMax_largeJumpProbability_le
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) p07PhasePoint
  norm_num at h ⊢
  exact h


/-- Actual standard-rate weighted tail at distance2, including the half-dimension boundary. -/
example : let x : BitString 4 := fun j => decide (j.val < 2)
    (2 : ℝ) * (∑ y : BitString 4, if 1 < 2 - oneCount y then
      onePlusOneTransition (1 / 4) (fun z : BitString 4 => -(oneCount z : ℝ)) x y else 0) ≤ 9/16 := by
  let x : BitString 4 := fun j => decide (j.val < 2)
  have hx : oneCount x = 2 := by norm_num [oneCount, x, Fin.sum_univ_succ]
  have h := minOneMax_weightedLargeJumpProbability_le x (by simpa only [hx] using (show 2 ≤ 2 by norm_num))
    (by simpa only [hx] using (show 2 * 2 ≤ 4 by norm_num))
  norm_num only [hx] at h ⊢
  exact h

/-- Actual standard-rate weighted tail at distance3, including the half-dimension boundary. -/
example : let x : BitString 6 := fun j => decide (j.val < 3)
    (3 : ℝ) * (∑ y : BitString 6, if 1 < 3 - oneCount y then
      onePlusOneTransition (1 / 6) (fun z : BitString 6 => -(oneCount z : ℝ)) x y else 0) ≤ 9/36 := by
  let x : BitString 6 := fun j => decide (j.val < 3)
  have hx : oneCount x = 3 := by norm_num [oneCount, x, Fin.sum_univ_succ]
  have h := minOneMax_weightedLargeJumpProbability_le x (by simpa only [hx] using (show 2 ≤ 3 by norm_num))
    (by simpa only [hx] using (show 2 * 3 ≤ 6 by norm_num))
  norm_num only [hx] at h ⊢
  exact h

/-- Actual standard-rate weighted tail at distance4, including the half-dimension boundary. -/
example : let x : BitString 8 := fun j => decide (j.val < 4)
    (4 : ℝ) * (∑ y : BitString 8, if 2 < 4 - oneCount y then
      onePlusOneTransition (1 / 8) (fun z : BitString 8 => -(oneCount z : ℝ)) x y else 0) ≤ 9/64 := by
  let x : BitString 8 := fun j => decide (j.val < 4)
  have hx : oneCount x = 4 := by norm_num [oneCount, x, Fin.sum_univ_succ]
  have h := minOneMax_weightedLargeJumpProbability_le x (by simpa only [hx] using (show 2 ≤ 4 by norm_num))
    (by simpa only [hx] using (show 2 * 4 ≤ 8 by norm_num))
  norm_num only [hx] at h ⊢
  exact h


/-- The odd-distance lattice correction uses the real, rather than floor, half bound. -/
example : 0 < Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ 5 / 9 := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  have h := log_div_le_half_scaled_harmonicGap 3 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num [harmonicReal, harmonic, Finset.sum_range_succ] at h ⊢
  exact h

/-- The exact source derivative is nonzero at a concrete interior point. -/
example : HasDerivAt (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
    Real.log (256 + 16 * t + 32 * Real.sqrt t)) (1 / 16) 4 := by
  have h := hasDerivAt_sourceOneMaxPotential 256 4 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Distinct square endpoints exercise the full source-potential decrement bound. -/
example : (2 * Real.log 6 - Real.log 640) - (2 * Real.log 5 - Real.log 496) ≤
    (harmonicReal 16 - harmonicReal 9) / 2 := by
  have h := sourceOneMaxPotential_goodJump_le 256 16 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith only [h]


/-- The source-centered clip vanishes at an actual terminal count, including zero. -/
example : let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) -
    Real.log (256 + 16 * x + 32 * Real.sqrt x)
    let V : ℕ → ℝ := fun i => F (max 4 (min (256 / 3) (i : ℝ))) - F 4
    V 0 = 0 ∧ V 4 = 0 := by
  have h := sourceOneMax_clippedPotential_bounds 256 4 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1 0 (by norm_num), h.2.1 4 (by norm_num)⟩

/-- Distinct pre-target endpoints retain the actual source decrement bounds. -/
example : 0 ≤ (2 * Real.log 4 - Real.log 384) - (2 * Real.log 3 - Real.log 304) ∧
    (2 * Real.log 4 - Real.log 384) - (2 * Real.log 3 - Real.log 304) ≤ 4 := by
  have h := (sourceOneMax_clippedPotential_bounds 256 1
    (by norm_num) (by norm_num) (by norm_num)).2.2 4 1 (by norm_num)
  norm_num at h ⊢
  exact h

/-- The real fractional cap is unchanged: counts above256/3 have equal potential. -/
example : let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) -
    Real.log (256 + 16 * x + 32 * Real.sqrt x)
    let V : ℕ → ℝ := fun i => F (max 1 (min (256 / 3) (i : ℝ))) - F 1
    0 ≤ V 100 ∧ V 100 = V 101 := by
  have h := sourceOneMax_clippedPotential_bounds 256 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1 100, ?_⟩
  norm_num


/-- Concrete actual local drift fixture: count2, residual target1. -/
example :
    let i := oneCount (fun j : Fin 256 => decide (j.val < 2))
    let N : ℝ := 256
    let p : ℝ := 1 / N
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (1 : ℝ) (min (N / 3) (j : ℝ))) - F (1 : ℝ)
    (∑ y : BitString 256, onePlusOneTransition p
      (fun z : BitString 256 => -(oneCount z : ℝ)) (fun j : Fin 256 => decide (j.val < 2)) y * (V i - V (oneCount y))) ≤
      ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)) *
        (1 + 2 / (i : ℝ)) *
        (p * (1 - p) ^ (256 - 1) *
          (1 + p / (1 - p) + ((256 - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i) + 9 / N ^ 2 := by
  have hc : oneCount (fun j : Fin 256 => decide (j.val < 2)) = 2 := by
    calc
      _ = (Finset.Iio (⟨2, by decide⟩ : Fin 256)).card := by
        have he : (Finset.univ.filter (fun j : Fin 256 => j.val < 2)) =
            Finset.Iio (⟨2, by decide⟩ : Fin 256) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
            Fin.lt_def]
        simpa only [oneCount, bitValue, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id] using
          congrArg Finset.card he
      _ = 2 := Fin.card_Iio _
  exact minOneMax_expectedClippedPotentialProgress_le (fun j : Fin 256 => decide (j.val < 2)) 1
    (by decide) (by norm_num) (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)


/-- Concrete actual local drift fixture: count86, residual target85. -/
example :
    let i := oneCount (fun j : Fin 256 => decide (j.val < 86))
    let N : ℝ := 256
    let p : ℝ := 1 / N
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (85 : ℝ) (min (N / 3) (j : ℝ))) - F (85 : ℝ)
    (∑ y : BitString 256, onePlusOneTransition p
      (fun z : BitString 256 => -(oneCount z : ℝ)) (fun j : Fin 256 => decide (j.val < 86)) y * (V i - V (oneCount y))) ≤
      ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)) *
        (1 + 2 / (i : ℝ)) *
        (p * (1 - p) ^ (256 - 1) *
          (1 + p / (1 - p) + ((256 - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i) + 9 / N ^ 2 := by
  have hc : oneCount (fun j : Fin 256 => decide (j.val < 86)) = 86 := by
    calc
      _ = (Finset.Iio (⟨86, by decide⟩ : Fin 256)).card := by
        have he : (Finset.univ.filter (fun j : Fin 256 => j.val < 86)) =
            Finset.Iio (⟨86, by decide⟩ : Fin 256) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
            Fin.lt_def]
        simpa only [oneCount, bitValue, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id] using
          congrArg Finset.card he
      _ = 86 := Fin.card_Iio _
  exact minOneMax_expectedClippedPotentialProgress_le (fun j : Fin 256 => decide (j.val < 86)) 85
    (by decide) (by norm_num) (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)


example :
    let N : ℝ := 4096
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (1 : ℝ) (min (N / 3) (j : ℝ))) - F (1 : ℝ)
    (∑ y : BitString 4096, onePlusOneTransition (1 / N)
      (fun z : BitString 4096 => -(oneCount z : ℝ)) (fun j : Fin 4096 => decide (j.val < 2)) y *
        (V (oneCount (fun j : Fin 4096 => decide (j.val < 2))) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  have hc : oneCount (fun j : Fin 4096 => decide (j.val < 2)) = 2 := by
    calc
      _ = (Finset.Iio (⟨2, by norm_num⟩ : Fin 4096)).card := by
        have he : (Finset.univ.filter (fun j : Fin 4096 => j.val < 2)) =
            Finset.Iio (⟨2, by norm_num⟩ : Fin 4096) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        simpa only [oneCount, bitValue, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id] using
          congrArg Finset.card he
      _ = 2 := Fin.card_Iio _
  exact minOneMax_expectedClippedPotentialProgress_le_sharp (fun j : Fin 4096 => decide (j.val < 2)) 1
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)

example :
    let N : ℝ := 4096
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (1365 : ℝ) (min (N / 3) (j : ℝ))) - F (1365 : ℝ)
    (∑ y : BitString 4096, onePlusOneTransition (1 / N)
      (fun z : BitString 4096 => -(oneCount z : ℝ)) (fun j : Fin 4096 => decide (j.val < 1366)) y *
        (V (oneCount (fun j : Fin 4096 => decide (j.val < 1366))) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  have hc : oneCount (fun j : Fin 4096 => decide (j.val < 1366)) = 1366 := by
    calc
      _ = (Finset.Iio (⟨1366, by norm_num⟩ : Fin 4096)).card := by
        have he : (Finset.univ.filter (fun j : Fin 4096 => j.val < 1366)) =
            Finset.Iio (⟨1366, by norm_num⟩ : Fin 4096) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        simpa only [oneCount, bitValue, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id] using
          congrArg Finset.card he
      _ = 1366 := Fin.card_Iio _
  exact minOneMax_expectedClippedPotentialProgress_le_sharp (fun j : Fin 4096 => decide (j.val < 1366)) 1365
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)


example :
    let N : ℝ := 4096
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (1) (min (N / 3) (j : ℝ))) - F (1)
    (∑ y : BitString 4096, onePlusOneTransition (1 / N)
      (fun z : BitString 4096 => -(oneCount z : ℝ)) (allOnes 4096) y *
        (V (oneCount (allOnes 4096)) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  exact minOneMax_expectedClippedPotentialProgress_le_global (allOnes 4096) (1)
    (by norm_num) (by norm_num) (by norm_num)

example :
    let N : ℝ := 4096
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max (1) (min (N / 3) (j : ℝ))) - F (1)
    (∑ y : BitString 4096, onePlusOneTransition (1 / N)
      (fun z : BitString 4096 => -(oneCount z : ℝ)) (allZeros 4096) y *
        (V (oneCount (allZeros 4096)) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  exact minOneMax_expectedClippedPotentialProgress_le_global (allZeros 4096) (1)
    (by norm_num) (by norm_num) (by norm_num)

example :
    let N : ℝ := 4096
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max ((4096 : ℝ) / 3) (min (N / 3) (j : ℝ))) - F ((4096 : ℝ) / 3)
    (∑ y : BitString 4096, onePlusOneTransition (1 / N)
      (fun z : BitString 4096 => -(oneCount z : ℝ)) (allOnes 4096) y *
        (V (oneCount (allOnes 4096)) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  exact minOneMax_expectedClippedPotentialProgress_le_global (allOnes 4096) ((4096 : ℝ) / 3)
    (by norm_num) (by norm_num) (by norm_num)

example :
    0 < ENNReal.ofReal ((1 - Real.log (12288 : ℝ) / (12288 : ℝ) ^ 2) * Real.exp 1 * (12288 : ℝ) *
      (2 * Real.log ((Real.sqrt ((12288 : ℝ) / 3) + 2) /
        (Real.sqrt ((12288 - 12287 : ℕ) : ℝ) + 2)) +
       Real.log (((12288 : ℝ) + 16 * ((12288 - 12287 : ℕ) : ℝ) + 32 * Real.sqrt ((12288 - 12287 : ℕ) : ℝ)) /
        ((12288 : ℝ) + 16 * ((12288 : ℝ) / 3) + 32 * Real.sqrt ((12288 : ℝ) / 3))))) ∧
    ENNReal.ofReal ((1 - Real.log (12288 : ℝ) / (12288 : ℝ) ^ 2) * Real.exp 1 * (12288 : ℝ) *
      (2 * Real.log ((Real.sqrt ((12288 : ℝ) / 3) + 2) /
        (Real.sqrt ((12288 - 12287 : ℕ) : ℝ) + 2)) +
       Real.log (((12288 : ℝ) + 16 * ((12288 - 12287 : ℕ) : ℝ) + 32 * Real.sqrt ((12288 - 12287 : ℕ) : ℝ)) /
        ((12288 : ℝ) + 16 * ((12288 : ℝ) / 3) + 32 * Real.sqrt ((12288 : ℝ) / 3))))) ≤
      ((2 : ENNReal) ^ 12288)⁻¹ * (∑ x : BitString 12288,
        runtimeSup (onePlusOneTransition (1 / (12288 : ℝ)) oneMaxReal)
          ({y : BitString 12288 | 12287 ≤ oneCount y} : Set (BitString 12288)) x) := by
  let G : ℝ := (2 * Real.log ((Real.sqrt ((12288 : ℝ) / 3) + 2) /
        (Real.sqrt ((12288 - 12287 : ℕ) : ℝ) + 2)) +
       Real.log (((12288 : ℝ) + 16 * ((12288 - 12287 : ℕ) : ℝ) + 32 * Real.sqrt ((12288 - 12287 : ℕ) : ℝ)) /
        ((12288 : ℝ) + 16 * ((12288 : ℝ) / 3) + 32 * Real.sqrt ((12288 : ℝ) / 3))))
  have hsqrt : Real.sqrt (4096 : ℝ) = 64 := by
    rw [show (4096 : ℝ) = (64 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
  have hid : 2 * Real.log (22 : ℝ) + Real.log (257/1664 : ℝ) =
      Real.log (31097/416 : ℝ) := by
    have hp : 2 * Real.log (22 : ℝ) = Real.log ((22 : ℝ)^2) := by
      simp only [Real.log_pow, Nat.cast_ofNat]
    rw [hp,
      ← Real.log_mul (by norm_num : (22 : ℝ)^2 ≠ 0) (by norm_num : (257/1664 : ℝ) ≠ 0)]
    congr 1
    norm_num
  have hGeq : G = Real.log (31097/416 : ℝ) := by
    norm_num [G, hsqrt, hid]
  have hGpos : 0 < G := by
    rw [hGeq]
    exact Real.log_pos (by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12288)
  have hfrac : Real.log (12288 : ℝ) / (12288 : ℝ)^2 < 1 :=
    (div_lt_one (by norm_num)).2 (by nlinarith only [hlog])
  have hcoef : 0 < 1 - Real.log (12288 : ℝ) / (12288 : ℝ)^2 := sub_pos.mpr hfrac
  constructor
  · apply ENNReal.ofReal_pos.mpr
    change 0 < (1 - Real.log (12288 : ℝ) / (12288 : ℝ)^2) * Real.exp 1 * (12288 : ℝ) * G
    exact mul_pos (mul_pos (mul_pos hcoef (Real.exp_pos 1)) (by norm_num)) hGpos
  · exact oneMax_source_T16_uniformRuntimeMean_lower (by norm_num : 4096 ≤ 12288)
      12287 (by norm_num) (by decide)

open MeasureTheory
open scoped MeasureTheory

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => ⊤
    (μ[X 0 - stoppedProcess X τ 0 | F 0] =ᵐ[μ]
      ∑ t ∈ Finset.range 0, μ[({ω : Unit | (t : WithTop ℕ) < τ ω}).indicator
        (X t - μ[X (t + 1) | F t]) | F 0]) ∧
      stoppedProcess X τ 0 () = (0 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => ⊤
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hi : ∀ t ≤ 0, Integrable (X t) μ := fun _ _ => integrable_const _
  refine ⟨adapted_stopped_conditionalDrift_identity μ F X hX τ hτ 0 hi, ?_⟩
  norm_num [stoppedProcess, stoppedValue, τ, X]

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => 0
    (μ[X 0 - stoppedProcess X τ 3 | F 0] =ᵐ[μ]
      ∑ t ∈ Finset.range 3, μ[({ω : Unit | (t : WithTop ℕ) < τ ω}).indicator
        (X t - μ[X (t + 1) | F t]) | F 0]) ∧
      stoppedProcess X τ 3 () = (0 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hi : ∀ t ≤ 3, Integrable (X t) μ := fun _ _ => integrable_const _
  refine ⟨adapted_stopped_conditionalDrift_identity μ F X hX τ hτ 3 hi, ?_⟩
  norm_num [stoppedProcess, stoppedValue, τ, X]

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => ⊤
    (μ[X 0 - stoppedProcess X τ 3 | F 0] =ᵐ[μ]
      ∑ t ∈ Finset.range 3, μ[({ω : Unit | (t : WithTop ℕ) < τ ω}).indicator
        (X t - μ[X (t + 1) | F t]) | F 0]) ∧
      stoppedProcess X τ 3 () = (3 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => ⊤
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hi : ∀ t ≤ 3, Integrable (X t) μ := fun _ _ => integrable_const _
  refine ⟨adapted_stopped_conditionalDrift_identity μ F X hX τ hτ 3 hi, ?_⟩
  norm_num [stoppedProcess, stoppedValue, τ, X]
  change ((((3 : ℕ) : WithTop ℕ).untopA : ℝ)) = 3
  rfl

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 5 else -2
    let τ : Unit → WithTop ℕ := fun _ => 1
    (μ[X 0 - stoppedProcess X τ 2 | F 0] =ᵐ[μ]
      ∑ t ∈ Finset.range 2, μ[({ω : Unit | (t : WithTop ℕ) < τ ω}).indicator
        (X t - μ[X (t + 1) | F t]) | F 0]) ∧
      stoppedProcess X τ 2 () = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 5 else -2
  let τ : Unit → WithTop ℕ := fun _ => 1
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hi : ∀ t ≤ 2, Integrable (X t) μ := fun _ _ => integrable_const _
  refine ⟨adapted_stopped_conditionalDrift_identity μ F X hX τ hτ 2 hi, ?_⟩
  norm_num [stoppedProcess, stoppedValue, τ, X]

open scoped Classical

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => 1
    let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 3
    (∀ᵐ ω ∂μ, (1 : ℝ) * μ[C | F 0] ω ≤ μ[X 0 - stoppedProcess X τ 3 | F 0] ω) ∧
    (∀ᵐ ω ∂μ, μ[X 0 - stoppedProcess X τ 3 | F 0] ω ≤ (3 : ℝ) * μ[C | F 0] ω) ∧
      C () = (1 : ℝ) ∧ stoppedProcess X τ 3 () = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => 1
  let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 3
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hInt : ∀ t ≤ 3, Integrable (X t) μ := fun _ _ => integrable_const _
  have hstep (t : ℕ) : X t - μ[X (t + 1) | F t] = (fun _ : Unit => (2 : ℝ)) := by
    change (fun _ : Unit => -2 * (t : ℝ)) - μ[(fun _ : Unit => -2 * ((t + 1 : ℕ) : ℝ)) | F t] = _
    rw [condExp_const (F.le t)]
    funext ω
    simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hlo : ∀ (t : ℕ), t < 3 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → 1 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t _
    exact Filter.Eventually.of_forall (fun ω _ => by
      have hh := congrFun (hstep t) ω
      change X t ω - μ[X (t + 1) | F t] ω = 2 at hh
      linarith only [hh])
  have hhi : ∀ (t : ℕ), t < 3 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → X t ω - μ[X (t + 1) | F t] ω ≤ 3 := by
    intro t _
    exact Filter.Eventually.of_forall (fun ω _ => by
      have hh := congrFun (hstep t) ω
      change X t ω - μ[X (t + 1) | F t] ω = 2 at hh
      linarith only [hh])
  have hb := adapted_stopped_conditionalDrift_bounds μ F X hX τ hτ 3 hInt 1 (3)
  refine ⟨hb.1 hlo, hb.2 hhi, ?_, ?_⟩
  · change (((min ((3 : ℕ) : WithTop ℕ) ((1 : ℕ) : WithTop ℕ)).untopA : ℕ) : ℝ) = 1
    rw [min_eq_right (by norm_num : ((1 : ℕ) : WithTop ℕ) ≤ ((3 : ℕ) : WithTop ℕ))]
    change ((1 : ℕ) : ℝ) = (1 : ℝ)
    norm_num
  · change (-2 : ℝ) * (((min ((3 : ℕ) : WithTop ℕ) ((1 : ℕ) : WithTop ℕ)).untopA : ℕ) : ℝ) = -2
    rw [min_eq_right (by norm_num : ((1 : ℕ) : WithTop ℕ) ≤ ((3 : ℕ) : WithTop ℕ))]
    change (-2 : ℝ) * ((1 : ℕ) : ℝ) = (-2 : ℝ)
    norm_num

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => ⊤
    let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 3
    (∀ᵐ ω ∂μ, (1 : ℝ) * μ[C | F 0] ω ≤ μ[X 0 - stoppedProcess X τ 3 | F 0] ω) ∧
    (∀ᵐ ω ∂μ, μ[X 0 - stoppedProcess X τ 3 | F 0] ω ≤ (3 : ℝ) * μ[C | F 0] ω) ∧
      C () = (3 : ℝ) ∧ stoppedProcess X τ 3 () = (-6 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => ⊤
  let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 3
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hInt : ∀ t ≤ 3, Integrable (X t) μ := fun _ _ => integrable_const _
  have hstep (t : ℕ) : X t - μ[X (t + 1) | F t] = (fun _ : Unit => (2 : ℝ)) := by
    change (fun _ : Unit => -2 * (t : ℝ)) - μ[(fun _ : Unit => -2 * ((t + 1 : ℕ) : ℝ)) | F t] = _
    rw [condExp_const (F.le t)]
    funext ω
    simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hlo : ∀ (t : ℕ), t < 3 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → 1 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t _
    exact Filter.Eventually.of_forall (fun ω _ => by
      have hh := congrFun (hstep t) ω
      change X t ω - μ[X (t + 1) | F t] ω = 2 at hh
      linarith only [hh])
  have hhi : ∀ (t : ℕ), t < 3 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → X t ω - μ[X (t + 1) | F t] ω ≤ 3 := by
    intro t _
    exact Filter.Eventually.of_forall (fun ω _ => by
      have hh := congrFun (hstep t) ω
      change X t ω - μ[X (t + 1) | F t] ω = 2 at hh
      linarith only [hh])
  have hb := adapted_stopped_conditionalDrift_bounds μ F X hX τ hτ 3 hInt 1 (3)
  refine ⟨hb.1 hlo, hb.2 hhi, ?_, ?_⟩
  · change (((min ((3 : ℕ) : WithTop ℕ) (⊤ : WithTop ℕ)).untopA : ℕ) : ℝ) = 3
    rw [min_eq_left le_top]
    change ((3 : ℕ) : ℝ) = (3 : ℝ)
    norm_num
  · change (-2 : ℝ) * (((min ((3 : ℕ) : WithTop ℕ) (⊤ : WithTop ℕ)).untopA : ℕ) : ℝ) = -6
    rw [min_eq_left le_top]
    change (-2 : ℝ) * ((3 : ℕ) : ℝ) = (-6 : ℝ)
    norm_num

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
    let τ : Unit → WithTop ℕ := fun _ => ⊤
    let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 0
    (∀ᵐ ω ∂μ, (3 : ℝ) * μ[C | F 0] ω ≤ μ[X 0 - stoppedProcess X τ 0 | F 0] ω) ∧
    (∀ᵐ ω ∂μ, μ[X 0 - stoppedProcess X τ 0 | F 0] ω ≤ (-1 : ℝ) * μ[C | F 0] ω) ∧
      C () = (0 : ℝ) ∧ stoppedProcess X τ 0 () = (0 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => -2 * (t : ℝ)
  let τ : Unit → WithTop ℕ := fun _ => ⊤
  let C : Unit → ℝ := stoppedProcess (fun (t : ℕ) (_ : Unit) => (t : ℝ)) τ 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hτ : IsStoppingTime F τ := by intro _; trivial
  have hInt : ∀ t ≤ 0, Integrable (X t) μ := fun _ _ => integrable_const _
  have hlo : ∀ (t : ℕ), t < 0 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → 3 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t ht
    omega
  have hhi : ∀ (t : ℕ), t < 0 → ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω → X t ω - μ[X (t + 1) | F t] ω ≤ -1 := by
    intro t ht
    omega
  have hb := adapted_stopped_conditionalDrift_bounds μ F X hX τ hτ 0 hInt 3 (-1)
  refine ⟨hb.1 hlo, hb.2 hhi, ?_, ?_⟩
  · change (((min ((0 : ℕ) : WithTop ℕ) (⊤ : WithTop ℕ)).untopA : ℕ) : ℝ) = 0
    rw [min_eq_left le_top]
    change ((0 : ℕ) : ℝ) = (0 : ℝ)
    norm_num
  · change (-2 : ℝ) * (((min ((0 : ℕ) : WithTop ℕ) (⊤ : WithTop ℕ)).untopA : ℕ) : ℝ) = 0
    rw [min_eq_left le_top]
    change (-2 : ℝ) * ((0 : ℕ) : ℝ) = (0 : ℝ)
    norm_num


open Filter
open scoped Classical MeasureTheory ENNReal

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∀ᵐ ω ∂μ, ENNReal.ofReal (3 : ℝ) * μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (X 0 ω - Y ω) | F 0] ω) ∧
      T () ≤ 1 ∧ 0 < T () ∧ X 1 () = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hle (ω : Unit) : T ω ≤ 1 :=
    hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      3 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht1 : t < 1 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      have ht0 : t = 0 := by omega
      subst t
      change 3 ≤ 1 - μ[(fun _ : Unit => (-2 : ℝ)) | F 0] ω
      rw [condExp_const (F.le 0)]
      norm_num)
  refine ⟨adapted_firstHit_conditionalRuntime_le_extendedBudget μ F X hX hInt 0 3 (by norm_num) hstep,
    hle (), ?_, by norm_num [X]⟩
  change (0 : WithTop ℕ) < hittingAfter X (Set.Iic (0 : ℝ)) 0 ()
  rw [lt_iff_not_ge]
  intro hbad
  obtain ⟨j, hj, hx⟩ := (hittingAfter_le_iff (i := (0 : ℕ))).mp hbad
  have hj0 : j = 0 := by simpa using hj.2
  norm_num [hj0, X] at hx

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun _ _ => -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∀ᵐ ω ∂μ, ENNReal.ofReal (7 : ℝ) * μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (X 0 ω - Y ω) | F 0] ω) ∧ T () = 0 := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun _ _ => -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hzero (ω : Unit) : T ω = 0 := le_antisymm
    (hittingAfter_le_of_mem (Nat.zero_le 0) (by norm_num [X])) bot_le
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      7 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by simp [hzero ω] at ht)
  exact ⟨adapted_firstHit_conditionalRuntime_le_extendedBudget μ F X hX hInt 0 7 (by norm_num) hstep,
    hzero ()⟩

-- A genuinely negative finite stopped decrement before the actual first hit.
example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
      { seq := fun t => if t = 0 then ⊥ else ⊤
        mono' := by
          intro i j hij
          by_cases hj : j = 0
          · have hi : i = 0 := by omega
            simp [hj, hi]
          · simp [hj]
        le' := fun _ => le_top }
    let X : ℕ → Bool → ℝ := fun t ω =>
      if t = 0 then 1 else if t = 1 then (if ω then 3 else -3) else -3
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∀ᵐ ω ∂μ, ENNReal.ofReal (1 : ℝ) * μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (X 0 ω - Y ω) | F 0] ω) ∧
      X 0 true - stoppedProcess X T 1 true = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply, Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun t => if t = 0 then ⊥ else ⊤
      mono' := by
        intro i j hij
        by_cases hj : j = 0
        · have hi : i = 0 := by omega
          simp [hj, hi]
        · simp [hj]
      le' := fun _ => le_top }
  let X : ℕ → Bool → ℝ := fun t ω =>
    if t = 0 then 1 else if t = 1 then (if ω then 3 else -3) else -3
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[⊥] (fun _ : Bool => (1 : ℝ))
      exact stronglyMeasurable_const
    · change StronglyMeasurable[if t = 0 then ⊥ else ⊤] (X t)
      rw [if_neg ht]
      exact (measurable_of_countable (X t)).stronglyMeasurable
  have hInt : ∀ t, Integrable (X t) μ := fun _ => Integrable.of_finite
  have hle (ω : Bool) : T ω ≤ 2 :=
    hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
  have hce : μ[X 1 | F 0] = (fun _ : Bool => (0 : ℝ)) := by
    change μ[X 1 | ⊥] = _
    rw [condExp_bot]
    funext ω
    simp [μ, integral_smul_measure, integral_count, X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      1 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht2 : t < 2 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      by_cases ht0 : t = 0
      · subst t
        rw [hce]
        norm_num [X]
      · have ht1 : t = 1 := by omega
        subst t
        have hpos : 0 < X 1 ω :=
          lt_of_not_ge (notMem_of_lt_hittingAfter ht (Nat.zero_le 1))
        change 1 ≤ X 1 ω - μ[(fun _ : Bool => (-3 : ℝ)) | F 1] ω
        rw [condExp_const (F.le 1)]
        cases ω <;> norm_num [X] at *)
  refine ⟨adapted_firstHit_conditionalRuntime_le_extendedBudget μ F X hX hInt 0 1 (by norm_num) hstep, ?_⟩
  have hbefore : (1 : WithTop ℕ) < T true := by
    change (1 : WithTop ℕ) < hittingAfter X (Set.Iic (0 : ℝ)) 0 true
    rw [lt_iff_not_ge]
    intro hbad
    obtain ⟨j, hj, hx⟩ := (hittingAfter_le_iff (i := (1 : ℕ))).mp hbad
    have hj1 : j ≤ 1 := hj.2
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> norm_num [X] at hx
  change X 0 true - X (min (1 : WithTop ℕ) (T true)).untopA true = -2
  rw [min_eq_left hbefore.le]
  norm_num [X]


open Filter Asymptotics
open scoped Classical ENNReal MeasureTheory

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
    (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
    Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
    ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      (X 0 ω - μ[Y | F 0] ω) / (3 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hle (ω : Unit) : T ω ≤ 1 :=
    hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      3 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht1 : t < 1 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      have ht0 : t = 0 := by omega
      subst t
      change 3 ≤ 1 - μ[(fun _ : Unit => (-2 : ℝ)) | F 0] ω
      rw [condExp_const (F.le 0)]
      norm_num)
  exact adapted_firstHit_conditionalRuntime_le_residual μ F X hX hInt 0 3
    (by norm_num) hstep (Integrable.of_finite :
      Integrable (fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω) μ)

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun _ _ => -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
    (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
    Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
    ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      (X 0 ω - μ[Y | F 0] ω) / (7 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun _ _ => -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hzero (ω : Unit) : T ω = 0 := le_antisymm
    (hittingAfter_le_of_mem (Nat.zero_le 0) (by norm_num [X])) bot_le
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      7 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by simp [hzero ω] at ht)
  exact adapted_firstHit_conditionalRuntime_le_residual μ F X hX hInt 0 7
    (by norm_num) hstep (Integrable.of_finite :
      Integrable (fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω) μ)

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
      { seq := fun t => if t = 0 then ⊥ else ⊤
        mono' := by
          intro i j hij
          by_cases hj : j = 0
          · have hi : i = 0 := by omega
            simp [hj, hi]
          · simp [hj]
        le' := fun _ => le_top }
    let X : ℕ → Bool → ℝ := fun t ω =>
      if t = 0 then 1 else if t = 1 then (if ω then 3 else -3) else -3
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
    (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
    Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
    ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      (X 0 ω - μ[Y | F 0] ω) / (1 : ℝ) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply, Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun t => if t = 0 then ⊥ else ⊤
      mono' := by
        intro i j hij
        by_cases hj : j = 0
        · have hi : i = 0 := by omega
          simp [hj, hi]
        · simp [hj]
      le' := fun _ => le_top }
  let X : ℕ → Bool → ℝ := fun t ω =>
    if t = 0 then 1 else if t = 1 then (if ω then 3 else -3) else -3
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[⊥] (fun _ : Bool => (1 : ℝ))
      exact stronglyMeasurable_const
    · change StronglyMeasurable[if t = 0 then ⊥ else ⊤] (X t)
      rw [if_neg ht]
      exact (measurable_of_countable (X t)).stronglyMeasurable
  have hInt : ∀ t, Integrable (X t) μ := fun _ => Integrable.of_finite
  have hle (ω : Bool) : T ω ≤ 2 :=
    hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
  have hce : μ[X 1 | F 0] = (fun _ : Bool => (0 : ℝ)) := by
    change μ[X 1 | ⊥] = _
    rw [condExp_bot]
    funext ω
    simp [μ, integral_smul_measure, integral_count, X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      1 ≤ X t ω - μ[X (t + 1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht2 : t < 2 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      by_cases ht0 : t = 0
      · subst t
        rw [hce]
        norm_num [X]
      · have ht1 : t = 1 := by omega
        subst t
        have hpos : 0 < X 1 ω :=
          lt_of_not_ge (notMem_of_lt_hittingAfter ht (Nat.zero_le 1))
        change 1 ≤ X 1 ω - μ[(fun _ : Bool => (-3 : ℝ)) | F 1] ω
        rw [condExp_const (F.le 1)]
        cases ω <;> norm_num [X] at *)
  exact adapted_firstHit_conditionalRuntime_le_residual μ F X hX hInt 0 1
    (by norm_num) hstep (Integrable.of_finite :
      Integrable (fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω) μ)



open scoped NNReal
open ECRuntime MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t+1) ω-X t ω| else 0 | F 0] ω ≤
      ((3 : ℝ≥0) : ℝ≥0∞)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω) ∧ X 1 () = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const

  have hle (ω : Unit) : T ω ≤ 1 := hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
  have hf0 : (fun ω : Unit => ENNReal.ofReal |X 1 ω-X 0 ω|) = (fun _ => (3 : ℝ≥0∞)) := by
    funext ω
    norm_num [X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((3 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht1 : t < 1 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      have ht0 : t = 0 := by omega
      subst t
      rw [hf0,condLExp_const (F.le 0) μ]
      norm_num)
  exact ⟨adapted_firstHit_conditionalAbsoluteVariation_le_clock μ F X hX 0 3 hstep, by norm_num [X]⟩

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun _ _ => -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t+1) ω-X t ω| else 0 | F 0] ω ≤
      ((0 : ℝ≥0) : ℝ≥0∞)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω) ∧ T () = 0 := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun _ _ => -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const

  have hzero (ω : Unit) : T ω = 0 := le_antisymm
    (hittingAfter_le_of_mem (Nat.zero_le 0) (by norm_num [X])) bot_le
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by simp [hzero ω] at ht)
  exact ⟨adapted_firstHit_conditionalAbsoluteVariation_le_clock μ F X hX 0 0 hstep,hzero ()⟩

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)+1
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t+1) ω-X t ω| else 0 | F 0] ω ≤
      ((1 : ℝ≥0) : ℝ≥0∞)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω) ∧ T () = ⊤ ∧
    (∑' t : ℕ, if (t : WithTop ℕ) < T () then ENNReal.ofReal |X (t+1) ()-X t ()| else 0) = ⊤ := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => (t : ℝ)+1
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const

  have htop (ω : Unit) : T ω = ⊤ := by
    apply hittingAfter_eq_top_iff.2
    intro t _
    change ¬ (t : ℝ)+1 ≤ 0
    have h := Nat.cast_nonneg (α := ℝ) t
    linarith only [h]
  have hf (t : ℕ) : (fun ω : Unit => ENNReal.ofReal |X (t+1) ω-X t ω|) = (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    have hd : X (t+1) ω-X t ω = 1 := by simp only [X,Nat.cast_add,Nat.cast_one]; ring
    rw [hd]
    norm_num
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    exact Filter.Eventually.of_forall (fun ω _ => by
      rw [hf t,condLExp_const (F.le t) μ]
      norm_num)
  refine ⟨adapted_firstHit_conditionalAbsoluteVariation_le_clock μ F X hX 0 1 hstep,htop (),?_⟩
  calc
    _ = ∑' _t : ℕ, (1 : ℝ≥0∞) := by
      apply tsum_congr
      intro t
      rw [if_pos (show (t : WithTop ℕ) < T () by rw [htop ()]; exact WithTop.coe_lt_top t)]
      exact congrFun (hf t) ()
    _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero


open ECRuntime MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let R := fun ω => ENat.toENNReal (T ω)
    let V := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t+1) ω-X t ω| else 0
    let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
    (∫⁻ ω, R ω ∂μ) = ∞ ∧ A = {true} ∧
      Integrable (fun ω => (V ω).toReal) (μ.restrict A) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply, Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  let R := fun ω => ENat.toENNReal (T ω)
  let V := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then ENNReal.ofReal |X (t+1) ω-X t ω| else 0
  let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
  have hX : StronglyAdapted F X := fun t => (measurable_of_countable (X t)).stronglyMeasurable
  have hTtrue : T true = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp h
      have hj0 : j = 0 := by
        rcases hj with ⟨_, hjlt⟩
        omega
      subst j
      norm_num [X] at hmem
  have hTfalse : T false = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro t _
    norm_num [X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [condLExp_eq_self (F.le t) μ (measurable_of_countable
      (fun ω => ENNReal.ofReal |X (t+1) ω-X t ω|))]
    exact Filter.Eventually.of_forall (fun ω _ => by
      cases ω <;> by_cases ht : t = 0 <;> norm_num [X, ht])
  have hcond : μ⁻[R | F 0] = R := condLExp_eq_self (F.le 0) μ (measurable_of_countable R)
  have hRfalse : R false = ∞ := by dsimp only [R]; rw [hTfalse]; rfl
  have hRtrue : R true = 1 := by dsimp only [R]; rw [hTtrue]; exact ENat.toENNReal_one
  have hA : A = {true} := by
    ext ω
    cases ω <;> simp [A, hcond, hRtrue, hRfalse]
  have hsum : (∑' ω : Bool, R ω) = ∞ := ENNReal.tsum_eq_top_of_eq_top ⟨false, hRfalse⟩
  have hglobal : (∫⁻ ω, R ω ∂μ) = ∞ := by
    change (∫⁻ ω, R ω ∂((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool))) = ∞
    rw [lintegral_smul_measure, lintegral_count, hsum]
    change (1/2 : ℝ≥0∞) * ∞ = ∞
    exact ENNReal.mul_top (by norm_num)
  have hlocal := adapted_firstHit_variation_integrable_on_clockSlice μ F X hX 0 1 1 hstep
  exact ⟨hglobal, hA, hlocal.2.2.2.2⟩

open ECRuntime MeasureTheory Filter
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let A := {ω | μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
    A = Set.univ ∧ Tendsto (fun m => ∫ ω in A, X 0 ω-stoppedProcess X T m ω ∂μ)
      atTop (nhds (3 : ℝ)) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  let A := {ω | μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hT (ω : Unit) : T ω = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp h
      have hj0 : j = 0 := by rcases hj with ⟨_, hjlt⟩; omega
      subst j
      norm_num [X] at hmem
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((3 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [condLExp_eq_self (F.le t) μ (measurable_of_countable _)]
    exact Filter.Eventually.of_forall (fun ω _ => by by_cases ht : t = 0 <;> norm_num [X, ht])
  have hr : (fun ω => ENat.toENNReal (T ω)) = (fun _ : Unit => (1 : ℝ≥0∞)) := by
    funext ω
    rw [hT ω]
    exact ENat.toENNReal_one
  have hA : A = Set.univ := by
    ext ω
    simp [A, hr, condLExp_const (F.le 0) μ]
  have hall := adapted_firstHit_stoppedResidual_dominated_on_clockSlice μ F X hX 0 3 1 hstep
  have hlim := hall.2.2.2
  change Tendsto (fun m => ∫ ω in A, X 0 ω-stoppedProcess X T m ω ∂μ) atTop
    (nhds (∫ ω in A, X 0 ω-(if T ω = ⊤ then 0 else X (T ω).untopA ω) ∂μ)) at hlim
  have hb : (fun ω => X 0 ω-(if T ω = ⊤ then 0 else X (T ω).untopA ω)) =
      (fun _ : Unit => (3 : ℝ)) := by
    funext ω
    norm_num [hT ω, X]
  rw [hb] at hlim
  have hthree : (∫ _ω in A, (3 : ℝ) ∂μ) = 3 := by rw [hA]; simp
  rw [hthree] at hlim
  exact ⟨hA, hlim⟩

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let R := fun ω => ENat.toENNReal (T ω)
    let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
    (∫⁻ ω, R ω ∂μ) = ∞ ∧ A = {true} ∧
      Integrable (fun ω => X 0 ω - (if T ω = ⊤ then 0 else X (T ω).untopA ω)) (μ.restrict A) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply, Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  let R := fun ω => ENat.toENNReal (T ω)
  let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
  have hX : StronglyAdapted F X := fun t => (measurable_of_countable (X t)).stronglyMeasurable
  have hTtrue : T true = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp h
      have hj0 : j = 0 := by
        rcases hj with ⟨_, hjlt⟩
        omega
      subst j
      norm_num [X] at hmem
  have hTfalse : T false = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro t _
    norm_num [X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [condLExp_eq_self (F.le t) μ (measurable_of_countable
      (fun ω => ENNReal.ofReal |X (t+1) ω-X t ω|))]
    exact Filter.Eventually.of_forall (fun ω _ => by
      cases ω <;> by_cases ht : t = 0 <;> norm_num [X, ht])
  have hcond : μ⁻[R | F 0] = R := condLExp_eq_self (F.le 0) μ (measurable_of_countable R)
  have hRfalse : R false = ∞ := by dsimp only [R]; rw [hTfalse]; rfl
  have hRtrue : R true = 1 := by dsimp only [R]; rw [hTtrue]; exact ENat.toENNReal_one
  have hA : A = {true} := by
    ext ω
    cases ω <;> simp [A, hcond, hRtrue, hRfalse]
  have hsum : (∑' ω : Bool, R ω) = ∞ := ENNReal.tsum_eq_top_of_eq_top ⟨false, hRfalse⟩
  have hglobal : (∫⁻ ω, R ω ∂μ) = ∞ := by
    change (∫⁻ ω, R ω ∂((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool))) = ∞
    rw [lintegral_smul_measure, lintegral_count, hsum]
    change (1/2 : ℝ≥0∞) * ∞ = ∞
    exact ENNReal.mul_top (by norm_num)
  have hlocal := adapted_firstHit_stoppedResidual_dominated_on_clockSlice μ F X hX 0 1 1 hstep
  exact ⟨hglobal, hA, hlocal.2.2.1⟩

open ECRuntime MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (hInt : ∀ (t : ℕ), Integrable (X t) μ)
    (k δ : ℝ) (hδ : 0 < δ) (c : ℝ≥0)
    (habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
      μ[fun ω => |X (t+1) ω-X t ω| | F t] ω ≤ (c : ℝ))
    (hcoord : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
      X t ω-μ[X (t+1) | F t] ω ≤ δ) :
    let T := hittingAfter X (Set.Iic k) 0
    let J : ℕ → Ω → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    (∀ (t : ℕ), Integrable (J t) μ) ∧
    (∀ m, ∀ᵐ ω ∂μ, μ[X 0-stoppedProcess X T m | F 0] ω ≤
      δ*μ[stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) T m | F 0] ω) ∧
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (X 0 ω-Y ω) | F 0] ω ≤
      ENNReal.ofReal δ*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω) := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  let J : ℕ → Ω → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
  have hT : IsStoppingTime F T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have habsNN : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ (c : ℝ≥0∞) := by
    intro t
    have hb := condLExp_ofReal (F t) (((hInt (t+1)).sub (hInt t)).abs)
      (Filter.Eventually.of_forall (fun ω => abs_nonneg (X (t+1) ω-X t ω)))
    filter_upwards [hb, habs t] with ω hbω hu ht
    change μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω =
      ENNReal.ofReal (μ[fun ω => |X (t+1) ω-X t ω| | F t] ω) at hbω
    rw [hbω]
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hu ht)
  have hmasked : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | F t] ω ≤ δ := by
    intro t
    have hs : MeasurableSet[F t] {ω | (t : WithTop ℕ) < T ω} := hT.measurableSet_gt t
    have hi := condExp_indicator ((hInt t).sub (hInt (t+1))) hs
    have hd := condExp_sub (hInt t) (hInt (t+1)) (F t)
    rw [condExp_of_stronglyMeasurable (F.le t) (hX t) (hInt t)] at hd
    filter_upwards [hi, hd, hcoord t] with ω hiω hdω hu ht
    calc
      μ[J t | F t] ω = ({ω | (t : WithTop ℕ) < T ω}).indicator
          (μ[X t-X (t+1) | F t]) ω := hiω
      _ = μ[X t-X (t+1) | F t] ω := Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℕ) < T ω} from ht) _
      _ = X t ω-μ[X (t+1) | F t] ω := hdω
      _ ≤ δ := hu ht
  have hfinite := adapted_firstHit_maskedSteps_integrable_and_finiteDrift μ F X hX k c δ habsNN
  exact ⟨hfinite.1, hfinite.2 hmasked,
    adapted_firstHit_conditionalRuntime_ge_extendedBudget μ F X hX k c δ hδ habsNN hmasked⟩

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else if t = 1 then 3 else -2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let J : ℕ → Unit → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
    let Y := fun ω => if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω
    (∀ (t : ℕ), Integrable (J t) μ) ∧
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (X 0 ω-Y ω) | F 0] ω ≤
      ENNReal.ofReal (5 : ℝ)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω) ∧
    J 0 () = (-2 : ℝ) ∧ T () = 2 ∧ X 2 () = (-2 : ℝ) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else if t = 1 then 3 else -2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  let J : ℕ → Unit → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hraw (t : ℕ) : |X (t+1) ()-X t ()| ≤ 5 := by
    by_cases h0 : t = 0
    · subst t; norm_num [X]
    · have hs0 : t+1 ≠ 0 := by omega
      have hs1 : t+1 ≠ 1 := by omega
      by_cases h1 : t = 1
      · subst t; norm_num [X]
      · norm_num [X, h0, h1, hs0, hs1]
  have habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((5 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [condLExp_eq_self (F.le t) μ
      (measurable_of_countable (fun ω => ENNReal.ofReal |X (t+1) ω-X t ω|))]
    exact Filter.Eventually.of_forall (fun ω _ => by
      cases ω
      simpa using ENNReal.ofReal_le_ofReal (hraw t))
  have hdata := adapted_firstHit_maskedSteps_integrable_and_finiteDrift μ F X hX 0 5 5 habs
  have hupper : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | F t] ω ≤ (5 : ℝ) := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t)
      (measurable_of_countable (J t)).stronglyMeasurable (hdata.1 t)]
    exact Filter.Eventually.of_forall (fun ω ht => by
      change ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1)) ω ≤ 5
      rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℕ) < T ω} from ht)]
      cases ω
      change X t ()-X (t+1) () ≤ 5
      calc
        _ ≤ |X t ()-X (t+1) ()| := le_abs_self _
        _ = |X (t+1) ()-X t ()| := abs_sub_comm _ _
        _ ≤ 5 := hraw t)
  have hTtwo : T () = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hmem⟩ := (hittingAfter_lt_iff (i := (2 : ℕ))).mp h
      have hj01 : j = 0 ∨ j = 1 := by
        rcases hj with ⟨_, hjlt⟩
        omega
      rcases hj01 with rfl | rfl <;> norm_num [X] at hmem
  have hnegative : J 0 () = (-2 : ℝ) := by
    change ({ω | (0 : WithTop ℕ) < T ω}).indicator (X 0-X 1) () = -2
    rw [Set.indicator_of_mem (show () ∈ {ω | (0 : WithTop ℕ) < T ω} by
      change (0 : WithTop ℕ) < T (); rw [hTtwo]; norm_num)]
    norm_num [X]
  exact ⟨hdata.1, adapted_firstHit_conditionalRuntime_ge_extendedBudget
    μ F X hX 0 5 5 (by norm_num) habs hupper, hnegative, hTtwo, by norm_num [X]⟩

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
    let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
    let R := fun ω => ENat.toENNReal (T ω)
    let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
    (∫⁻ ω, R ω ∂μ) = ∞ ∧ A = {true} ∧
      (∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal
        (X 0 ω-(if T ω = ⊤ then (0 : ℝ) else X (T ω).untopA ω)) | F 0] ω ≤
        ENNReal.ofReal (1 : ℝ)*μ⁻[R | F 0] ω) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply, Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Bool → ℝ := fun t ω => if ω then (if t = 0 then 1 else 0) else 2
  let T := hittingAfter X (Set.Iic (0 : ℝ)) 0
  let R := fun ω => ENat.toENNReal (T ω)
  let A := {ω | μ⁻[R | F 0] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞)}
  have hX : StronglyAdapted F X := fun t => (measurable_of_countable (X t)).stronglyMeasurable
  have hTtrue : T true = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp h
      have hj0 : j = 0 := by
        rcases hj with ⟨_, hjlt⟩
        omega
      subst j
      norm_num [X] at hmem
  have hTfalse : T false = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro t _
    norm_num [X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [condLExp_eq_self (F.le t) μ (measurable_of_countable
      (fun ω => ENNReal.ofReal |X (t+1) ω-X t ω|))]
    exact Filter.Eventually.of_forall (fun ω _ => by
      cases ω <;> by_cases ht : t = 0 <;> norm_num [X, ht])
  have hcond : μ⁻[R | F 0] = R := condLExp_eq_self (F.le 0) μ (measurable_of_countable R)
  have hRfalse : R false = ∞ := by dsimp only [R]; rw [hTfalse]; rfl
  have hRtrue : R true = 1 := by dsimp only [R]; rw [hTtrue]; exact ENat.toENNReal_one
  have hA : A = {true} := by
    ext ω
    cases ω <;> simp [A, hcond, hRtrue, hRfalse]
  have hsum : (∑' ω : Bool, R ω) = ∞ := ENNReal.tsum_eq_top_of_eq_top ⟨false, hRfalse⟩
  have hglobal : (∫⁻ ω, R ω ∂μ) = ∞ := by
    change (∫⁻ ω, R ω ∂((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool))) = ∞
    rw [lintegral_smul_measure, lintegral_count, hsum]
    change (1/2 : ℝ≥0∞) * ∞ = ∞
    exact ENNReal.mul_top (by norm_num)
  let J : ℕ → Bool → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
  have hdata := adapted_firstHit_maskedSteps_integrable_and_finiteDrift μ F X hX 0 1 1 hstep
  have hupper : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | F t] ω ≤ (1 : ℝ) := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t)
      (measurable_of_countable (J t)).stronglyMeasurable (hdata.1 t)]
    exact Filter.Eventually.of_forall (fun ω ht => by
      change ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1)) ω ≤ 1
      rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℕ) < T ω} from ht)]
      cases ω <;> by_cases ht0 : t = 0 <;> norm_num [X, ht0])
  exact ⟨hglobal, hA, adapted_firstHit_conditionalRuntime_ge_extendedBudget
    μ F X hX 0 1 1 (by norm_num) hstep hupper⟩

open ECRuntime MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else if t = 1 then 0 else -7
    let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
    T () = 1 ∧ X 2 () = (-7 : ℝ) ∧
    (∀ᵐ ω ∂μ, ENNReal.ofReal (1 : ℝ)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      ENNReal.ofReal (1+Real.log (X 0 ω/1))) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 1 else if t = 1 then 0 else -7
  let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro h
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (1 : ℕ))).mp h
      have hj0 : j = 0 := by rcases hj with ⟨_,hjlt⟩; omega
      subst j
      norm_num [X] at hmem
  have hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) ≤ T ω → 0 ≤ X t ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht1 : t ≤ 1 := by exact_mod_cast ht
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num [X])
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1 : ℝ)*X t ω ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht0 : t = 0 := by
        have htNat : t < 1 := by exact_mod_cast ht
        omega
      subst t
      norm_num [X])
  exact ⟨hT (),by norm_num [X],adapted_strictFirstHit_multiplicative_conditionalRuntime_upper
    μ F X hX hInt 1 1 (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hnonneg hstep⟩

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
      { seq := fun t => if t = 0 then ⊥ else ⊤
        mono' := by
          intro i j hij
          by_cases hj : j = 0
          · have hi : i = 0 := by omega
            simp [hj,hi]
          · simp [hj]
        le' := fun _ => le_top }
    let X : ℕ → Bool → ℝ := fun t ω =>
      if t = 0 then 2 else if t = 1 then (if ω then 3 else 0) else if t = 2 then 0 else -7
    let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
    X 0 true < X 1 true ∧ X 3 true = (-7 : ℝ) ∧
    (∀ᵐ ω ∂μ, ENNReal.ofReal (1/4 : ℝ)*μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      ENNReal.ofReal (1+Real.log (X 0 ω/1))) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply,Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun t => if t = 0 then ⊥ else ⊤
      mono' := by
        intro i j hij
        by_cases hj : j = 0
        · have hi : i = 0 := by omega
          simp [hj,hi]
        · simp [hj]
      le' := fun _ => le_top }
  let X : ℕ → Bool → ℝ := fun t ω =>
    if t = 0 then 2 else if t = 1 then (if ω then 3 else 0) else if t = 2 then 0 else -7
  let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
  have hX : StronglyAdapted F X := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[⊥] (fun _ : Bool => (2 : ℝ))
      exact stronglyMeasurable_const
    · change StronglyMeasurable[if t = 0 then ⊥ else ⊤] (X t)
      rw [if_neg ht]
      exact (measurable_of_countable (X t)).stronglyMeasurable
  have hInt : ∀ t, Integrable (X t) μ := fun _ => Integrable.of_finite
  have hle (ω : Bool) : T ω ≤ 2 := hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
  have hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) ≤ T ω → 0 ≤ X t ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht2 : t ≤ 2 := by exact_mod_cast ht.trans (hle ω)
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
        cases ω <;> norm_num [X])
  have hce : μ[X 1 | F 0] = (fun _ : Bool => (3/2 : ℝ)) := by
    change μ[X 1 | ⊥] = _
    rw [condExp_bot]
    funext ω
    norm_num [μ,integral_smul_measure,integral_count,X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1/4 : ℝ)*X t ω ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht2 : t < 2 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      by_cases ht0 : t = 0
      · subst t
        rw [hce]
        norm_num [X]
      · have ht1 : t = 1 := by omega
        subst t
        change (1/4 : ℝ)*X 1 ω ≤ X 1 ω-μ[(fun _ : Bool => (0 : ℝ)) | F 1] ω
        rw [condExp_const (F.le 1)]
        cases ω <;> norm_num [X])
  exact ⟨by norm_num [X],by norm_num [X],
    adapted_strictFirstHit_multiplicative_conditionalRuntime_upper μ F X hX hInt 1 (1/4)
      (by norm_num) (by norm_num) (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hnonneg hstep⟩

open ECRuntime MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory Classical

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let h : ℝ → ℝ := fun x => if x < 2 then 1 else 2
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 0 else -7
    let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
    T () = 2 ∧ X 3 () = (-7 : ℝ) ∧
      (1/h 1+(∫ z in (1 : ℝ)..3, 1/h z)) = (5/2 : ℝ) ∧
      (∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ENNReal.ofReal (5/2 : ℝ)) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let h : ℝ → ℝ := fun x => if x < 2 then 1 else 2
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 0 else -7
  let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
  have hmono : Monotone h := by
    intro x y hxy
    by_cases hx : x < 2
    · by_cases hy : y < 2 <;> norm_num [h,hx,hy]
    · have hy : ¬ y < 2 := fun hy => hx (lt_of_le_of_lt hxy hy)
      simp [h,hx,hy]
  have hpos (x : ℝ) : 0 < h x := by dsimp only [h]; split_ifs <;> norm_num
  have hanti : Antitone (fun x : ℝ => 1/h x) := by
    intro x y hxy
    exact one_div_le_one_div_of_le (hpos x) (hmono hxy)
  have hint (u v : ℝ) : IntervalIntegrable (fun x : ℝ => 1/h x) volume u v := hanti.intervalIntegrable
  have h12 : (∫ z in (1 : ℝ)..2, 1/h z) = 1 := by
    calc
      _ = ∫ _z in (1 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (by intro z hz; simp [h,hz.2])
      _ = 1 := by norm_num
  have h23 : (∫ z in (2 : ℝ)..3, 1/h z) = (1/2 : ℝ) := by
    calc
      _ = ∫ _z in (2 : ℝ)..3, (1/2 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
          (by intro z hz; simp [h,not_lt.mpr hz.1.le])
      _ = 1/2 := by norm_num
  have hval : 1/h 1+(∫ z in (1 : ℝ)..3, 1/h z) = (5/2 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 1 2) (hint 2 3),h12,h23]
    norm_num [h]
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (2 : ℕ))).mp ht
      have hj01 : j = 0 ∨ j = 1 := by rcases hj with ⟨_,hjlt⟩; omega
      rcases hj01 with rfl | rfl <;> norm_num [X] at hmem
  have hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) ≤ T ω → 0 ≤ X t ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht2 : t ≤ 2 := by exact_mod_cast ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> norm_num [X])
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      h (X t ω) ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht2 : t < 2 := by exact_mod_cast ht
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num [X,h])
  have hbound := adapted_strictFirstHit_variable_conditionalRuntime_upper μ F X hX hInt 1
    (by norm_num) h (hmono.monotoneOn _) (fun x _ => hpos x)
    (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hnonneg hstep
  refine ⟨hT (),by norm_num [X],hval,?_⟩
  filter_upwards [hbound] with ω hb
  change μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ENNReal.ofReal (1/h 1+∫ z in (1 : ℝ)..3, 1/h z) at hb
  rwa [hval] at hb

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let h : ℝ → ℝ := fun x => if x < 1 then -7 else if x ≤ 2 then 1 else 2
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else if t = 1 then 1 else if t = 2 then 0 else -7
    let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
    h 0 < 0 ∧ T () = 2 ∧
      (1/h 1+(∫ z in (1 : ℝ)..2, 1/h z)) = (2 : ℝ) ∧
      (∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ENNReal.ofReal (2 : ℝ)) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let h : ℝ → ℝ := fun x => if x < 1 then -7 else if x ≤ 2 then 1 else 2
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else if t = 1 then 1 else if t = 2 then 0 else -7
  let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
  have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : ¬ x < 1 := not_lt.mpr hx
    have hy1 : ¬ y < 1 := not_lt.mpr hy
    by_cases hx2 : x ≤ 2
    · by_cases hy2 : y ≤ 2 <;> norm_num [h,hx1,hy1,hx2,hy2]
    · have hy2 : ¬ y ≤ 2 := fun hy2 => hx2 (hxy.trans hy2)
      simp [h,hx1,hy1,hx2,hy2]
  have hpos (x : ℝ) (hx : (1 : ℝ) ≤ x) : 0 < h x := by
    have hx1 : ¬ x < 1 := not_lt.mpr hx
    dsimp only [h]
    rw [if_neg hx1]
    split_ifs <;> norm_num
  have h12 : (∫ z in (1 : ℝ)..2, 1/h z) = 1 := by
    calc
      _ = ∫ _z in (1 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
          (by intro z hz; simp [h,not_lt.mpr hz.1.le,hz.2.le])
      _ = 1 := by norm_num
  have hval : 1/h 1+(∫ z in (1 : ℝ)..2, 1/h z) = (2 : ℝ) := by rw [h12]; norm_num [h]
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (2 : ℕ))).mp ht
      have hj01 : j = 0 ∨ j = 1 := by rcases hj with ⟨_,hjlt⟩; omega
      rcases hj01 with rfl | rfl <;> norm_num [X] at hmem
  have hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) ≤ T ω → 0 ≤ X t ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht2 : t ≤ 2 := by exact_mod_cast ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> norm_num [X])
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      h (X t ω) ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht2 : t < 2 := by exact_mod_cast ht
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num [X,h])
  have hbound := adapted_strictFirstHit_variable_conditionalRuntime_upper μ F X hX hInt 1
    (by norm_num) h hmono hpos (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hnonneg hstep
  refine ⟨by norm_num [h],hT (),hval,?_⟩
  filter_upwards [hbound] with ω hb
  change μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ENNReal.ofReal (1/h 1+∫ z in (1 : ℝ)..2, 1/h z) at hb
  rwa [hval] at hb


example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 0 else -2
    let T := hittingAfter X (Set.Iio (-1 : ℝ)) 0
    T () = 1 ∧ (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ (2 : ℝ)) ∧
      (∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ ENNReal.ofReal (2 : ℝ)) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 0 else -2
  let T := hittingAfter X (Set.Iio (-1 : ℝ)) 0
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (1 : ℕ))).mp ht
      have hj0 : j = 0 := by rcases hj with ⟨_,hjlt⟩; omega
      subst j
      norm_num [X] at hmem
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1 : ℝ) ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht1 : t < 1 := by exact_mod_cast ht
      have ht0 : t = 0 := by omega
      subst t
      norm_num [X])
  have hb := adapted_strictFirstHit_variable_conditionalRuntime_overshoot μ F X hX hInt
    (-1) (fun _ => 1) (by intro x hx y hy hxy; exact le_rfl)
    (by intro x hx; norm_num) (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hstep
  have hbudget :
      (fun ω => ENNReal.ofReal
        (((-1 : ℝ)-(if T ω = ⊤ then -1 else X (T ω).untopA ω))/1+
          ∫ z in (-1 : ℝ)..X 0 ω, 1/(1 : ℝ))) = fun _ : Unit => ENNReal.ofReal (2 : ℝ) := by
    funext ω
    rw [hT ω]
    norm_num [X]
  have hY : (fun ω => if T ω = ⊤ then (-1 : ℝ) else X (T ω).untopA ω) =
      fun _ : Unit => (-2 : ℝ) := by
    funext ω
    rw [hT ω]
    norm_num [X]
  have hYInt : Integrable (fun ω => if T ω = ⊤ then (-1 : ℝ) else X (T ω).untopA ω) μ := by
    rw [hY]
    exact integrable_const _
  have ho := adapted_strictFirstHit_variable_conditionalRuntime_residual μ F X hX hInt
    (-1) (fun _ => 1) (by intro x hx y hy hxy; exact le_rfl)
    (by intro x hx; norm_num) (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hstep hYInt
  have hor : ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ (2 : ℝ) := by
    have hh := ho.2.2.2
    change ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      ((-1 : ℝ)-μ[fun ω => if T ω = ⊤ then (-1 : ℝ) else X (T ω).untopA ω | F 0] ω)/1+
        ∫ z in (-1 : ℝ)..X 0 ω, 1/(1 : ℝ) at hh
    rw [hY,condExp_const (F.le 0)] at hh
    norm_num [X] at hh ⊢
    exact hh
  refine ⟨hT (),ho.1,ho.2.2.1,hor,?_⟩
  change ∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤ _ at hb
  rw [hbudget] at hb
  have hc : μ⁻[fun _ : Unit => ENNReal.ofReal (2 : ℝ) | F 0] = fun _ => ENNReal.ofReal (2 : ℝ) :=
    condLExp_eq_self (F.le 0) μ measurable_const
  rwa [hc] at hb

example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
      { seq := fun t => if t = 0 then ⊥ else ⊤
        mono' := by
          intro i j hij
          by_cases hj : j = 0
          · have hi : i = 0 := by omega
            simp [hj,hi]
          · simp [hj]
        le' := fun _ => le_top }
    let X : ℕ → Bool → ℝ := fun t ω =>
      if t = 0 then 2 else if t = 1 then (if ω then 3 else -1) else if t = 2 then -1 else -7
    let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
    X 0 true < X 1 true ∧ X 1 false = (-1 : ℝ) ∧
    (∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal
        (1-(if T ω = ⊤ then 1 else X (T ω).untopA ω)+
          ∫ z in (1 : ℝ)..X 0 ω, 1/(1 : ℝ)) | F 0] ω) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply,Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun t => if t = 0 then ⊥ else ⊤
      mono' := by
        intro i j hij
        by_cases hj : j = 0
        · have hi : i = 0 := by omega
          simp [hj,hi]
        · simp [hj]
      le' := fun _ => le_top }
  let X : ℕ → Bool → ℝ := fun t ω =>
    if t = 0 then 2 else if t = 1 then (if ω then 3 else -1) else if t = 2 then -1 else -7
  let T := hittingAfter X (Set.Iio (1 : ℝ)) 0
  have hX : StronglyAdapted F X := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[⊥] (fun _ : Bool => (2 : ℝ))
      exact stronglyMeasurable_const
    · change StronglyMeasurable[if t = 0 then ⊥ else ⊤] (X t)
      rw [if_neg ht]
      exact (measurable_of_countable (X t)).stronglyMeasurable
  have hInt : ∀ t, Integrable (X t) μ := fun _ => Integrable.of_finite
  have hle (ω : Bool) : T ω ≤ 2 := hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [X])
  have hce : μ[X 1 | F 0] = (fun _ : Bool => (1 : ℝ)) := by
    change μ[X 1 | ⊥] = _
    rw [condExp_bot]
    funext ω
    norm_num [μ,integral_smul_measure,integral_count,X]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1 : ℝ) ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω ht => by
      have ht2 : t < 2 := by exact_mod_cast lt_of_lt_of_le ht (hle ω)
      by_cases ht0 : t = 0
      · subst t
        rw [hce]
        norm_num [X]
      · have ht1 : t = 1 := by omega
        subst t
        have hax : (1 : ℝ) ≤ X 1 ω :=
          le_of_not_gt (notMem_of_lt_hittingAfter ht (Nat.zero_le 1))
        change (1 : ℝ) ≤ X 1 ω-μ[(fun _ : Bool => (-1 : ℝ)) | F 1] ω
        rw [condExp_const (F.le 1)]
        cases ω with
        | false => norm_num [X] at hax
        | true => norm_num [X])
  refine ⟨by norm_num [X],by norm_num [X],?_⟩
  change ∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
    μ⁻[fun ω => ENNReal.ofReal
      (1-(if T ω = ⊤ then 1 else X (T ω).untopA ω)+∫ z in (1 : ℝ)..X 0 ω, 1/(1 : ℝ)) | F 0] ω
  simpa only [div_one] using
    (adapted_strictFirstHit_variable_conditionalRuntime_overshoot μ F X hX hInt 1
      (fun _ => 1) (by intro x hx y hy hxy; exact le_rfl)
      (by intro x hx; norm_num) (Filter.Eventually.of_forall (fun _ => by norm_num [X])) hstep)

example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let w : Fin 1 → ℝ := fun _ => 1
    let x : BitString 1 := fun _ => false
    let y := mutateWithMask x {0}
    selectedAfterMask (edgeSubsetFitness ends w 2) x {0} = y ∧
      Nat.card (edgeSubsetGraph ends y).ConnectedComponent <
        Nat.card (edgeSubsetGraph ends x).ConnectedComponent ∧
      selectedAfterMask (edgeSubsetFitness ends w 2) y {0} = y := by
  classical
  let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
  let w : Fin 1 → ℝ := fun _ => 1
  let x : BitString 1 := fun _ => false
  let y := mutateWithMask x {0}
  have hw : ∀ i, 0 ≤ w i := fun _ => by norm_num [w]
  have hp : (∑ i, w i) < (2 : ℝ) := by norm_num [w,Fin.sum_univ_one]
  have hempty : edgeSubsetGraph ends x = ⊥ := by
    ext u v
    simp [edgeSubsetGraph,x]
  have hbridge : ¬ (edgeSubsetGraph ends x).Reachable (ends 0).1 (ends 0).2 := by
    rw [hempty,SimpleGraph.reachable_bot]
    norm_num [ends]
  have hs := edgeSubset_selected_singleton_bridge ends w hw 2 hp x 0 rfl hbridge
  have hlt : Nat.card (edgeSubsetGraph ends y).ConnectedComponent <
      Nat.card (edgeSubsetGraph ends x).ConnectedComponent := by
    simpa only [hs.1] using hs.2
  refine ⟨hs.1,hlt,?_⟩
  have hno := edgeSubset_selected_components_le ends w hw 2 hp y {0}
  have hinv : mutateWithMask y {0} = x := mutateWithMask_involutive x {0}
  unfold selectedAfterMask elitistSelect
  split_ifs with ha
  · have hsel : selectedAfterMask (edgeSubsetFitness ends w 2) y {0} = x := by
      change elitistSelect (edgeSubsetFitness ends w 2) y (mutateWithMask y {0}) = x
      rw [elitistSelect,if_pos ha,hinv]
    rw [hsel] at hno
    exact False.elim ((not_le_of_gt hlt) hno)
  · rfl

-- A weak penalty really changes scalar selection: component-only selection
-- would accept this bridge,but the original zero-penalty weight objective rejects it.
example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let w : Fin 1 → ℝ := fun _ => 1
    let x : BitString 1 := fun _ => false
    selectedAfterMask (edgeSubsetFitness ends w 0) x {0} = x := by
  classical
  dsimp only
  unfold selectedAfterMask elitistSelect edgeSubsetFitness
  norm_num [mutateWithMask,flipBit,Fin.sum_univ_one]

example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let x : BitString 1 := fun _ => false
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 1) (1/3 : ℝ)
      (by norm_num) (by norm_num)
    let C : BitString 1 → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
    Nat.card {i : Fin 1 // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2} = 1 ∧
      C x ≤ 2 ∧ (C x-1)/3 ≤ C x-∑ y, law.transition (edgeSubsetFitness ends (fun _ => 1) 2) x y*C y := by
  classical
  let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
  let x : BitString 1 := fun _ => false
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 1) (1/3 : ℝ)
    (by norm_num) (by norm_num)
  let C : BitString 1 → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [edgeSubsetGraph,ends]
  have hG : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop]
    exact SimpleGraph.connected_top
  have hempty : edgeSubsetGraph ends x = ⊥ := by
    ext u v
    simp [edgeSubsetGraph,x]
  have huse (i : Fin 1) : ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2 := by
    rw [hempty,SimpleGraph.reachable_bot]
    norm_num [ends]
  have hcard : Nat.card {i : Fin 1 // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2} = 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [huse]
  have hc : C x ≤ 2 := by
    have hh := edgeSubset_components_le_useful_card_add_one ends x hG
    rw [hcard] at hh
    dsimp only [C]
    exact_mod_cast hh
  have hd := edgeSubset_transition_component_drift ends (fun _ => (1 : ℝ))
    (by intro i; norm_num) 2 (by norm_num [Fin.sum_univ_one]) law x hG
  dsimp only at hd
  simp only [Nat.cast_one,div_one] at hd
  change (C x-1)*law.oneBitMass ≤
    C x-∑ y, law.transition (edgeSubsetFitness ends (fun _ => 1) 2) x y*C y at hd
  have hmass : law.oneBitMass = (1/3 : ℝ) := by
    rw [StaticUnaryUnbiasedMutation.independentBitLaw_oneBitMass]
    norm_num
  rw [hmass] at hd
  refine ⟨hcard,hc,?_⟩
  change (C x-1)/3 ≤ C x-∑ y, law.transition (edgeSubsetFitness ends (fun _ => 1) 2) x y*C y
  calc
    (C x-1)/3 = (C x-1)*(1/3 : ℝ) := by ring
    _ ≤ _ := hd

example :
    let ends : Fin 0 → Fin 1 × Fin 1 := fun i => Fin.elim0 i
    let x : BitString 0 := fun _ => false
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 0) (1/3 : ℝ)
      (by norm_num) (by norm_num)
    let C : BitString 0 → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
    Nat.card {i : Fin 0 // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2} = 0 ∧
      C x ≤ 1 ∧ (0 : ℝ) ≤ C x-∑ y, law.transition (edgeSubsetFitness ends (fun _ => 1) 1) x y*C y := by
  classical
  let ends : Fin 0 → Fin 1 × Fin 1 := fun i => Fin.elim0 i
  let x : BitString 0 := fun _ => false
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 0) (1/3 : ℝ)
    (by norm_num) (by norm_num)
  let C : BitString 0 → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
  have hempty : edgeSubsetGraph ends (fun _ => true) = ⊥ := by
    ext u v
    simp [edgeSubsetGraph]
  have hG : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [hempty]
    exact SimpleGraph.connected_bot_iff.mpr ⟨inferInstance,inferInstance⟩
  have hcard : Nat.card {i : Fin 0 // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2} = 0 := by
    simp
  have hc : C x ≤ 1 := by
    have hh := edgeSubset_components_le_useful_card_add_one ends x hG
    rw [hcard] at hh
    dsimp only [C]
    exact_mod_cast hh
  have hd := edgeSubset_transition_component_drift ends (fun _ => (1 : ℝ))
    (by intro i; exact Fin.elim0 i) 1 (by norm_num) law x hG
  refine ⟨hcard,hc,?_⟩
  simpa only [Nat.cast_zero,div_zero,mul_zero] using hd

example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let x : BitString 1 := fun _ => false
    let full : BitString 1 := fun _ => true
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 1) (1/3 : ℝ)
      (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends (fun _ => 1) 2)
    let target := {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ 1}
    runtimeSup P target x ≤ ENNReal.ofReal (3 : ℝ) ∧
      runtimeSup P target x < ⊤ ∧ runtimeSup P target full = 0 ∧
      runtimeSup P {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ 3} x = 0 := by
  classical
  let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
  let x : BitString 1 := fun _ => false
  let full : BitString 1 := fun _ => true
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 1) (1/3 : ℝ)
    (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends (fun _ => 1) 2)
  let target := {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ 1}
  have htop : edgeSubsetGraph ends full = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [edgeSubsetGraph,ends,full]
  have hG : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop]
    exact SimpleGraph.connected_top
  have hempty : edgeSubsetGraph ends x = ⊥ := by
    ext u v
    simp [edgeSubsetGraph,x]
  have huse (i : Fin 1) : ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2 := by
    rw [hempty,SimpleGraph.reachable_bot]
    norm_num [ends]
  have hcard : Nat.card {i : Fin 1 // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2} = 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [huse]
  have hw : ∀ i : Fin 1, (0 : ℝ) ≤ 1 := fun _ => by norm_num
  have hp : (∑ _i : Fin 1, (1 : ℝ)) < 2 := by norm_num [Fin.sum_univ_one]
  have hcount : Nat.card (edgeSubsetGraph ends x).ConnectedComponent = 2 := by
    have hu := edgeSubset_components_le_useful_card_add_one ends x hG
    rw [hcard] at hu
    have hs := (edgeSubset_selected_singleton_bridge ends (fun _ => 1) hw 2 hp x 0 rfl (huse 0)).2
    have hcpos : 0 < Nat.card (edgeSubsetGraph ends
        (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 2) x {0})).ConnectedComponent := Nat.card_pos
    omega
  have hmass : law.oneBitMass = (1/3 : ℝ) := by
    rw [StaticUnaryUnbiasedMutation.independentBitLaw_oneBitMass]
    norm_num
  have hq : 0 < law.oneBitMass/((1 : ℕ) : ℝ) := by rw [hmass]; norm_num
  have hb := edgeSubset_fixedTarget_runtimeSup_upper ends (fun _ => 1) hw 2 hp law hq hG 1 (by norm_num) x
  have hB : (if Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ 1 then (0 : ℝ) else
      (1+Real.log (((Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)-1)/((1 : ℕ) : ℝ)))/
        (law.oneBitMass/((1 : ℕ) : ℝ))) = 3 := by
    rw [hcount,hmass]
    norm_num
  rw [hB] at hb
  have hfullG : (edgeSubsetGraph ends full).Connected := hG
  letI : Subsingleton (edgeSubsetGraph ends full).ConnectedComponent :=
    hfullG.preconnected.subsingleton_connectedComponent
  have hfull : Nat.card (edgeSubsetGraph ends full).ConnectedComponent = 1 := Nat.card_unique
  have hz := edgeSubset_fixedTarget_runtimeSup_upper ends (fun _ => 1) hw 2 hp law hq hG 1 (by norm_num) full
  have hfull_le : Nat.card (edgeSubsetGraph ends full).ConnectedComponent ≤ 1 := hfull.le
  simp only [if_pos hfull_le,ENNReal.ofReal_zero,le_zero_iff] at hz
  have ht := edgeSubset_fixedTarget_runtimeSup_upper ends (fun _ => 1) hw 2 hp law hq hG 3 (by norm_num) x
  have hx3 : Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ 3 := by omega
  simp only [if_pos hx3,ENNReal.ofReal_zero,le_zero_iff] at ht
  exact ⟨hb,lt_of_le_of_lt hb ENNReal.ofReal_lt_top,hz,ht⟩

example :
    let ends : Fin 2 → Fin 3 × Fin 3 := fun i => if i = 0 then (0,1) else (1,2)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 2) (1/2 : ℝ)
      (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends (fun _ => 1) 3)
    let mean : ℕ → ENNReal := fun k => ((2 : ENNReal)^2)⁻¹ *
      (∑ x : BitString 2, runtimeSup P {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} x)
    mean 1 ≤ ENNReal.ofReal (4 : ℝ) ∧
      mean 2 ≤ ENNReal.ofReal (4*(1-Real.log 2)) ∧ mean 1 < ⊤ := by
  classical
  let ends : Fin 2 → Fin 3 × Fin 3 := fun i => if i = 0 then (0,1) else (1,2)
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := 2) (1/2 : ℝ)
    (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends (fun _ => 1) 3)
  let mean : ℕ → ENNReal := fun k => ((2 : ENNReal)^2)⁻¹ *
    (∑ x : BitString 2, runtimeSup P {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} x)
  have h01 : (edgeSubsetGraph ends (fun _ => true)).Adj (0 : Fin 3) 1 := by
    change (∃ i : Fin 2, true = true ∧ s((ends i).1,(ends i).2) = s((0 : Fin 3),1)) ∧ _
    exact ⟨⟨0,rfl,by simp [ends]⟩,by norm_num⟩
  have h12 : (edgeSubsetGraph ends (fun _ => true)).Adj (1 : Fin 3) 2 := by
    change (∃ i : Fin 2, true = true ∧ s((ends i).1,(ends i).2) = s((1 : Fin 3),2)) ∧ _
    exact ⟨⟨1,rfl,by norm_num [ends]⟩,by decide⟩
  have hG : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    refine { preconnected := ?_ }
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.symm
    · exact SimpleGraph.Reachable.rfl
    · exact h12.reachable
    · exact (h01.reachable.trans h12.reachable).symm
    · exact h12.reachable.symm
    · exact SimpleGraph.Reachable.rfl
  have hw : ∀ i : Fin 2, (0 : ℝ) ≤ 1 := fun _ => by norm_num
  have hp : (∑ _i : Fin 2, (1 : ℝ)) < 3 := by norm_num [Fin.sum_univ_two]
  have hmass : law.oneBitMass = (1/2 : ℝ) := by
    rw [StaticUnaryUnbiasedMutation.independentBitLaw_oneBitMass]
    norm_num
  have hq : 0 < law.oneBitMass/((2 : ℕ) : ℝ) := by rw [hmass]; norm_num
  have h1 := edgeSubset_uniform_fixedTarget_runtimeMean_upper ends (fun _ => 1) hw 3 hp law hq hG
    (by norm_num : 2 ≤ 2) 1 (by norm_num) (by norm_num)
  have h2 := edgeSubset_uniform_fixedTarget_runtimeMean_upper ends (fun _ => 1) hw 3 hp law hq hG
    (by norm_num : 2 ≤ 2) 2 (by norm_num) (by norm_num)
  have hB1 : (1+Real.log ((((2 : ℕ) : ℝ)-1)/((1 : ℕ) : ℝ)))/(law.oneBitMass/((2 : ℕ) : ℝ)) = 4 := by
    rw [hmass]
    norm_num
  have hlog : Real.log ((((2 : ℕ) : ℝ)-1)/((2 : ℕ) : ℝ)) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hB2 : (1+Real.log ((((2 : ℕ) : ℝ)-1)/((2 : ℕ) : ℝ)))/(law.oneBitMass/((2 : ℕ) : ℝ)) =
      4*(1-Real.log 2) := by
    rw [hmass,hlog]
    ring
  rw [hB1] at h1
  rw [hB2] at h2
  exact ⟨h1,h2,lt_of_le_of_lt h1 ENNReal.ofReal_lt_top⟩


/-- C1 isolated target with a nonzero actual terminal residual. -/
example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else 1
    let T := hittingAfter X (Set.Iic (1 : ℝ)) 0
    T () = 1 ∧ (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ (1 : ℝ)) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else 1
  let T := hittingAfter X (Set.Iic (1 : ℝ)) 0
  let D : Set ℝ := {1,2}
  have hs : D ∩ Set.Ioi 1 = {(2 : ℝ)} := by
    ext x
    simp only [D,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_Ioi]
    constructor
    · rintro ⟨hx,hlt⟩
      rcases hx with rfl | hx
      · norm_num at hlt
      · exact hx
    · intro hx
      subst x
      norm_num
  have ha : sInf (D ∩ Set.Ioi 1) = (2 : ℝ) := by rw [hs]; simp
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (1 : ℕ))).mp ht
      have hj0 : j = 0 := by rcases hj with ⟨_,hjlt⟩; omega
      subst j
      norm_num [X] at hmem
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1/2 : ℝ)*X t ω ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht1 : t < 1 := by exact_mod_cast ht
      have ht0 : t = 0 := by omega
      subst t
      norm_num [X])
  have hDn : ∀ x ∈ D, 0 ≤ x := by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · have hx' : x = 2 := hx
      rw [hx']; norm_num
  have hD : ∀ t ω, X t ω ∈ D := by
    intro t ω
    by_cases ht : t = 0 <;> simp [X,ht,D]
  have hb := adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual μ F X hX hInt
    D hDn hD 1 (by simp [D]) (by rw [ha]; norm_num)
    (Filter.Eventually.of_forall (fun _ => by rw [ha]; norm_num [X]))
    (1/2) (by norm_num) hstep
  have hY : (fun ω => if T ω = ⊤ then sInf (D ∩ Set.Ioi 1) else X (T ω).untopA ω) =
      fun _ : Unit => (1 : ℝ) := by
    funext ω
    rw [hT ω]
    norm_num [X]
  refine ⟨hT (),hb.1,hb.2.2.1,?_⟩
  have hbound := hb.2.2.2
  change ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
    (1-μ[fun ω => if T ω = ⊤ then sInf (D ∩ Set.Ioi 1) else X (T ω).untopA ω | F 0] ω/
      sInf (D ∩ Set.Ioi 1)+Real.log (X 0 ω/sInf (D ∩ Set.Ioi 1)))/(1/2) at hbound
  rw [hY,condExp_const (F.le 0),ha] at hbound
  norm_num [X] at hbound
  exact hbound


/-- C1 separated/gapless domain enclosures and genuinely different target clocks. -/
example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else 1
    let T := hittingAfter X (Set.Iic (1 : ℝ)) 0
    T () = 1 ∧ hittingAfter X (Set.Iio (1 : ℝ)) 0 () = ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ (1 : ℝ)) ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ 2*Real.log 2) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℕ → Unit → ℝ := fun t _ => if t = 0 then 2 else 1
  let T := hittingAfter X (Set.Iic (1 : ℝ)) 0
  let D : Set ℝ := {1,2}
  have hs : D ∩ Set.Ioi 1 = {(2 : ℝ)} := by
    ext x
    simp only [D,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_Ioi]
    constructor
    · rintro ⟨hx,hlt⟩
      rcases hx with rfl | hx
      · norm_num at hlt
      · exact hx
    · intro hx
      subst x
      norm_num
  have ha : sInf (D ∩ Set.Ioi 1) = (2 : ℝ) := by rw [hs]; simp
  have hX : StronglyAdapted F X := fun _ => stronglyMeasurable_const
  have hInt : ∀ t, Integrable (X t) μ := fun _ => integrable_const _
  have hT (ω : Unit) : T ω = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [X])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (1 : ℕ))).mp ht
      have hj0 : j = 0 := by rcases hj with ⟨_,hjlt⟩; omega
      subst j
      norm_num [X] at hmem
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      (1/2 : ℝ)*X t ω ≤ X t ω-μ[X (t+1) | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t) (hX (t+1)) (hInt (t+1))]
    exact Filter.Eventually.of_forall (fun ω ht => by
      rw [hT ω] at ht
      have ht1 : t < 1 := by exact_mod_cast ht
      have ht0 : t = 0 := by omega
      subst t
      norm_num [X])
  have hDn : ∀ x ∈ D, 0 ≤ x := by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · have hx' : x = 2 := hx
      rw [hx']; norm_num
  have hD : ∀ t ω, X t ω ∈ D := by
    intro t ω
    by_cases ht : t = 0 <;> simp [X,ht,D]
  have hb := adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos μ F X hX hInt
    D hDn hD 1 (by simp [D]) (by rw [ha]; norm_num)
    (Filter.Eventually.of_forall (fun _ => by rw [ha]; norm_num [X]))
    (1/2) (by norm_num) hstep
  have hstrict : hittingAfter X (Set.Iio (1 : ℝ)) 0 () = ⊤ := by
    rw [hittingAfter_eq_top_iff]
    intro j _
    by_cases hj : j = 0 <;> norm_num [X,hj]
  have hsGap : Set.Ici (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioi]
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by linarith,hx⟩
  have haGap : sInf (Set.Ici (0 : ℝ) ∩ Set.Ioi 1) = 1 := by rw [hsGap,csInf_Ioi]
  have hDGap : ∀ t ω, X t ω ∈ Set.Ici (0 : ℝ) := by
    intro t ω
    by_cases ht : t = 0 <;> norm_num [X,ht]
  have hg := adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos μ F X hX hInt
    (Set.Ici 0) (fun _ hx => hx) hDGap 1 (by norm_num)
    (by rw [haGap]; norm_num)
    (Filter.Eventually.of_forall (fun _ => by rw [haGap]; norm_num [X]))
    (1/2) (by norm_num) hstep
  have hY : (fun ω => if T ω = ⊤ then (1 : ℝ) else X (T ω).untopA ω) =
      fun _ : Unit => (1 : ℝ) := by
    funext ω
    rw [hT ω]
    norm_num [X]
  refine ⟨hT (),hstrict,hb.1,hb.2.2.1,?_,?_⟩
  ·
    have hbound := hb.2.2.2
    change ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      (1-μ[fun ω => if T ω = ⊤ then (1 : ℝ) else X (T ω).untopA ω | F 0] ω/
        sInf (D ∩ Set.Ioi 1)+Real.log (X 0 ω/sInf (D ∩ Set.Ioi 1)))/(1/2) at hbound
    rw [hY,condExp_const (F.le 0),ha] at hbound
    norm_num [X] at hbound
    exact hbound
  · have hbound := hg.2.2.2
    change ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
      (1-μ[fun ω => if T ω = ⊤ then (1 : ℝ) else X (T ω).untopA ω | F 0] ω/
        sInf (Set.Ici (0 : ℝ) ∩ Set.Ioi 1)+Real.log (X 0 ω/sInf (Set.Ici (0 : ℝ) ∩ Set.Ioi 1)))/(1/2) at hbound
    rw [hY,condExp_const (F.le 0),haGap] at hbound
    norm_num [X] at hbound
    have he : Real.log 2/(1/2 : ℝ) = 2*Real.log 2 := by ring
    rw [he] at hbound
    exact hbound


/-- Unequal rates,mixed top initialization,and the source coarse inequality. -/
example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
    let L : ℕ → Bool → ℕ := fun t ω => if ω then min t 2 else 2
    let T := hittingAfter L {(2 : ℕ)} 0
    T true = 2 ∧ T false = 0 ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ if ω then (3 : ℝ) else 0) ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤ (3/2 : ℝ≥0∞) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply,Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let L : ℕ → Bool → ℕ := fun t ω => if ω then min t 2 else 2
  let p : ℕ → ℝ := fun i => if i = 0 then 1/2 else 1
  let T := hittingAfter L {(2 : ℕ)} 0
  have hp : ∀ i, i < 2 → 0 < p i := by
    intro i hi
    by_cases h : i = 0 <;> norm_num [p,h]
  have hL : StronglyAdapted F L := fun t => (measurable_of_countable (L t)).stronglyMeasurable
  have hbound : ∀ t ω, L t ω ≤ 2 := by
    intro t ω
    cases ω
    · simp [L]
    · exact Nat.min_le_right t 2
  have helite : ∀ t, ∀ᵐ ω ∂μ, L t ω ≤ L (t+1) ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω => by
      cases ω with
      | false => simp [L]
      | true => change min t 2 ≤ min (t+1) 2; omega)
  have hprogress : ∀ t, ∀ᵐ ω ∂μ, L t ω < 2 →
      p (L t ω) ≤ μ[fun ω => if L t ω < L (t+1) ω then (1 : ℝ) else 0 | F t] ω := by
    intro t
    rw [condExp_of_stronglyMeasurable (F.le t)
      (measurable_of_countable (fun ω : Bool => if L t ω < L (t+1) ω then (1 : ℝ) else 0)).stronglyMeasurable
      (Integrable.of_finite)]
    exact Filter.Eventually.of_forall (fun ω ht => by
      cases ω
      · norm_num [L] at ht
      · have hi : t = 0 ∨ t = 1 := by change min t 2 < 2 at ht; omega
        rcases hi with rfl | rfl <;> norm_num [L,p])
  have hb := adapted_fitnessLevels_conditionalRuntime_upper μ F 2 p hp L hL hbound helite hprogress
  have hT : T true = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [L])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (2 : ℕ))).mp ht
      have hj2 : j < 2 := hj.2
      have hm : min j 2 = 2 := hmem
      omega
  have hT0 : T false = 0 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 0) (by norm_num [L])
    · exact bot_le
  have hR0 : (∑ j ∈ Finset.Ico 0 2, (p j)⁻¹) = (3 : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    norm_num [p,Finset.sum_range_succ]
  have hR1 : (∑ j ∈ Finset.Ico 1 2, (p j)⁻¹) = (1 : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    norm_num [p,Finset.sum_range_succ]
  have hRc : ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ if ω then (3 : ℝ) else 0 := by
    filter_upwards [hb.2.2.2.1] with ω hr
    cases ω
    · simpa [L] using hr
    · change μ[fun ω => ((T ω).untopA : ℝ) | F 0] true ≤ (∑ j ∈ Finset.Ico 0 2, (p j)⁻¹) at hr
      rw [hR0] at hr
      exact hr
  have hf0 : {ω : Bool | L 0 ω = 0} = {true} := by ext ω; cases ω <;> norm_num [L]
  have hf1 : {ω : Bool | L 0 ω = 1} = ∅ := by ext ω; cases ω <;> norm_num [L]
  have hm := hb.2.2.2.2
  change (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤
    ∑ i ∈ Finset.range 2, μ {ω | L 0 ω = i}*ENNReal.ofReal (∑ j ∈ Finset.Ico i 2, (p j)⁻¹) at hm
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hf0,hf1,hR0,hR1] at hm
  simp only [measure_empty,zero_mul,add_zero] at hm
  have hmass : μ {true} = (1/2 : ℝ≥0∞) := by norm_num [μ,Measure.smul_apply,smul_eq_mul]
  have hthree : ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) := by norm_num
  rw [hmass,hthree] at hm
  have hscale : (1/2 : ℝ≥0∞)*3 = 3/2 := by
    simp only [div_eq_mul_inv,one_mul]
    exact mul_comm (2 : ℝ≥0∞)⁻¹ 3
  rw [hscale] at hm
  exact ⟨hT,hT0,hb.1,hRc,hm⟩

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let p : ℕ → ℝ := fun i => if i = 0 then 1 else 1/2
    (∑ i ∈ Finset.range 2, μ {(_ω : Unit) | (1 : ℕ) = i}*
      ENNReal.ofReal (∑ j ∈ Finset.Ico i 2, (p j)⁻¹)) ≤ (3 : ℝ≥0∞) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let p : ℕ → ℝ := fun i => if i = 0 then 1 else 1/2
  have hp : ∀ i, i < 2 → 0 < p i := by
    intro i hi
    by_cases h : i = 0 <;> norm_num [p,h]
  have hb := fitnessLevels_initialMean_le_total μ 2 p hp (fun _ : Unit => 1)
    measurable_const (fun _ => by norm_num)
  have hs : (∑ j ∈ Finset.Ico 0 2, (p j)⁻¹) = (3 : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    norm_num [p,Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 2, μ {(_ω : Unit) | (1 : ℕ) = i}*
    ENNReal.ofReal (∑ j ∈ Finset.Ico i 2, (p j)⁻¹)) ≤
      ENNReal.ofReal (∑ j ∈ Finset.Ico 0 2, (p j)⁻¹) at hb
  rw [hs] at hb
  have hc : ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) := by norm_num
  rw [hc] at hb
  exact hb



/-- Sharp refined-potential rows,including positive target mass under nonterminal viscosity. -/
example :
    let s : ℕ → ℝ := fun i => if i = 0 then 1 else if i = 1 then 1/2 else 1/4
    let γ : ℕ → ℕ → ℝ := fun i j =>
      if i = 0 then (if j = 1 then 1/2 else 1/4) else if i = 1 then 1/2 else 1
    let a := fun k : ℕ => if k < 3 then (s k)⁻¹ else 0
    let G := fun i : ℕ => a i+(1/2 : ℝ)*∑ k ∈ Finset.Ico (i+1) 3, a k
    Antitone G ∧ (∀ i, i ≤ 3 → G i = if i < 3 then 4 else 0) ∧
      (∀ i, i < 3 → 1 ≤ ∑ j ∈ Finset.Ico (i+1) 4, (s i*γ i j)*(G i-G j)) ∧
      (∀ i, i < 3 → (∑ j ∈ Finset.Ico (i+1) 4, (s i*γ i j)*(G i-G j)) = 1) ∧
      (∀ i, i < 3 → (∑ j ∈ Finset.Ico (i+1) 4, s i*γ i j) ≤ 1) := by
  classical
  let s : ℕ → ℝ := fun i => if i = 0 then 1 else if i = 1 then 1/2 else 1/4
  let γ : ℕ → ℕ → ℝ := fun i j =>
    if i = 0 then (if j = 1 then 1/2 else 1/4) else if i = 1 then 1/2 else 1
  let a := fun k : ℕ => if k < 3 then (s k)⁻¹ else 0
  let G := fun i : ℕ => a i+(1/2 : ℝ)*∑ k ∈ Finset.Ico (i+1) 3, a k
  have hs : ∀ i, i < 3 → 0 < s i := by
    intro i hi
    interval_cases i <;> norm_num [s]
  have hadj : ∀ i, i+1 < 3 → (1-(1/2 : ℝ))*s i ≤ s (i+1) := by
    intro i hi
    have hi2 : i < 2 := by omega
    interval_cases i <;> norm_num [s]
  have hnorm : ∀ i, i < 3 → ∑ j ∈ Finset.Ico (i+1) 4, γ i j = 1 := by
    intro i hi
    interval_cases i <;> norm_num [γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  have hvisc : ∀ i j, i < j → j < 3 →
      γ i j ≤ (1/2 : ℝ)*∑ k ∈ Finset.Ico j 4, γ i k := by
    intro i j hij hj
    have hi : i < 3 := hij.trans hj
    interval_cases i <;> interval_cases j
    all_goals first | omega | norm_num [γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  have hc := refinedFitnessLevels_potential_certificate 3 s hs (1/2) (by norm_num) hadj γ hnorm hvisc
  refine ⟨hc.1,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i <;> norm_num [G,a,s,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  · intro i hi
    exact hc.2.2 i hi (fun j => s i*γ i j) (fun _ _ _ => le_rfl)
  · intro i hi
    interval_cases i <;> norm_num [G,a,s,γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  · intro i hi
    interval_cases i <;> norm_num [s,γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]


/-- Actual changing-history transition masses and the initialized refined runtime bound. -/
example :
    letI : MeasurableSpace Bool := ⊤
    let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
    let L : ℕ → Bool → ℕ := fun t ω =>
      if t = 0 then 0 else if t = 1 then (if ω then 1 else 2) else 2
    let T := hittingAfter L {(2 : ℕ)} 0
    T true = 2 ∧ T false = 1 ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤ (3/2 : ℝ≥0∞) := by
  classical
  letI : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := (1/2 : ℝ≥0∞) • Measure.count
  letI : IsProbabilityMeasure μ := ⟨by
    change ((1/2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
    rw [Measure.smul_apply,Measure.count_univ]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun t => if t = 0 then ⊥ else ⊤
      mono' := by
        intro i j hij
        by_cases hj : j = 0
        · have hi : i = 0 := by omega
          simp [hj,hi]
        · simp [hj]
      le' := fun _ => le_top }
  let L : ℕ → Bool → ℕ := fun t ω =>
    if t = 0 then 0 else if t = 1 then (if ω then 1 else 2) else 2
  let T := hittingAfter L {(2 : ℕ)} 0
  let s : ℕ → ℝ := fun _ => 1
  let γ : ℕ → ℕ → ℝ := fun i _ => if i = 0 then 1/2 else 1
  let a := fun k : ℕ => if k < 2 then (s k)⁻¹ else 0
  let G := fun i : ℕ => a i+(1/2 : ℝ)*∑ k ∈ Finset.Ico (i+1) 2, a k
  have hs : ∀ i, i < 2 → 0 < s i := by intro i hi; norm_num [s]
  have hadj : ∀ i, i+1 < 2 → (1-(1/2 : ℝ))*s i ≤ s (i+1) := by
    intro i hi
    norm_num [s]
  have hnorm : ∀ i, i < 2 → ∑ j ∈ Finset.Ico (i+1) 3, γ i j = 1 := by
    intro i hi
    interval_cases i <;> norm_num [γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  have hvisc : ∀ i j, i < j → j < 2 →
      γ i j ≤ (1/2 : ℝ)*∑ k ∈ Finset.Ico j 3, γ i k := by
    intro i j hij hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst i
    subst j
    norm_num [γ,Finset.sum_Ico_eq_sub,Finset.sum_range_succ]
  have hL : StronglyAdapted F L := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[⊥] (fun _ : Bool => (0 : ℕ))
      exact stronglyMeasurable_const
    · change StronglyMeasurable[if t = 0 then ⊥ else ⊤] (L t)
      rw [if_neg ht]
      exact (measurable_of_countable (L t)).stronglyMeasurable
  have hbound : ∀ t ω, L t ω ≤ 2 := by
    intro t ω
    by_cases h0 : t = 0
    · simp [L,h0]
    · by_cases h1 : t = 1
      · cases ω <;> norm_num [L,h0,h1]
      · simp [L,h0,h1]
  have helite : ∀ t, ∀ᵐ ω ∂μ, L t ω ≤ L (t+1) ω := by
    intro t
    exact Filter.Eventually.of_forall (fun ω => by
      by_cases h0 : t = 0
      · subst t
        norm_num [L]
      · by_cases h1 : t = 1
        · subst t
          cases ω <;> norm_num [L]
        · simp [L,h0,h1])
  have hCE0 (j : ℕ) (hj : j = 1 ∨ j = 2) :
      μ[fun ω => if L 1 ω = j then (1 : ℝ) else 0 | F 0] = fun _ => (1/2 : ℝ) := by
    change μ[fun ω => if L 1 ω = j then (1 : ℝ) else 0 | ⊥] = _
    rw [condExp_bot]
    funext ω
    rcases hj with rfl | rfl <;> norm_num [μ,integral_smul_measure,integral_count,L]
  have htrans : ∀ t, ∀ᵐ ω ∂μ, ∀ j, L t ω < j → j ≤ 2 →
      s (L t ω)*γ (L t ω) j ≤
        μ[fun ω => if L (t+1) ω = j then (1 : ℝ) else 0 | F t] ω := by
    intro t
    by_cases ht0 : t = 0
    · subst t
      exact Filter.Eventually.of_forall (fun ω j hij hj => by
        have hj' : j = 1 ∨ j = 2 := by norm_num [L] at hij; omega
        rw [hCE0 j hj']
        norm_num [L,s,γ])
    · have hCE (j : ℕ) : μ[fun ω => if L (t+1) ω = j then (1 : ℝ) else 0 | F t] =
          fun ω => if L (t+1) ω = j then (1 : ℝ) else 0 := by
        apply condExp_of_stronglyMeasurable (F.le t)
        · change StronglyMeasurable[if t = 0 then ⊥ else ⊤]
            (fun ω => if L (t+1) ω = j then (1 : ℝ) else 0)
          rw [if_neg ht0]
          exact (measurable_of_countable _).stronglyMeasurable
        · exact Integrable.of_finite
      exact Filter.Eventually.of_forall (fun ω j hij hj => by
        rw [hCE j]
        by_cases ht1 : t = 1
        · subst t
          cases ω
          · norm_num [L] at hij
            omega
          · have hj2 : j = 2 := by norm_num [L] at hij; omega
            subst j
            norm_num [L,s,γ]
        · have hLv : L t ω = 2 := by simp [L,ht0,ht1]
          rw [hLv] at hij
          omega)
  have hb := adapted_refinedFitnessLevels_conditionalRuntime_upper μ F 2 s hs (1/2)
    (by norm_num) hadj γ hnorm hvisc L hL hbound helite htrans
  have hTtrue : T true = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by norm_num [L])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (2 : ℕ))).mp ht
      have he : j = 0 ∨ j = 1 := by rcases hj with ⟨_,hj⟩; omega
      rcases he with rfl | rfl <;> norm_num [L] at hmem
  have hTfalse : T false = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [L])
    · apply le_of_not_gt
      intro ht
      obtain ⟨j,hj,hmem⟩ := (hittingAfter_lt_iff (i := (1 : ℕ))).mp ht
      have he : j = 0 := by rcases hj with ⟨_,hj⟩; omega
      subst j
      norm_num [L] at hmem
  have hG0 : G 0 = (3/2 : ℝ) := by
    have hI : Finset.Ico 1 2 = {1} := by decide
    norm_num [G,a,s,hI,Finset.filter_singleton]
  have hf0 : {ω : Bool | L 0 ω = 0} = Set.univ := by ext ω; norm_num [L]
  have hf1 : {ω : Bool | L 0 ω = 1} = ∅ := by ext ω; norm_num [L]
  have hm := hb.2.2.2.2
  change (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤
    ∑ i ∈ Finset.range 2, μ {ω | L 0 ω = i}*ENNReal.ofReal (G i) at hm
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hf0,hf1,
    measure_univ,measure_empty,one_mul,zero_mul,add_zero] at hm
  rw [hG0] at hm
  have hnum : ENNReal.ofReal (3/2 : ℝ) = (3/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hnum] at hm
  exact ⟨hTtrue,hTfalse,hb.1,hb.2.2.1,hm⟩



/-- info: @adapted_firstHit_conditionalRuntime_ge_threshold : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ] (F : Filtration ℕ inst) (X : ℕ → Ω → ℝ),
  StronglyAdapted F X →
    ∀ (k : ℝ) (c : ℝ≥0) (δ : ℝ),
      0 < δ →
        (∀ (t : ℕ),
            ∀ᵐ (ω : Ω) ∂μ,
              ↑t < hittingAfter X (Set.Iic k) 0 ω → μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ↑F t] ω ≤ ↑c) →
          have T := hittingAfter X (Set.Iic k) 0;
          have J := fun t => {ω | ↑t < T ω}.indicator (X t - X (t + 1));
          (∀ (t : ℕ), ∀ᵐ (ω : Ω) ∂μ, ↑t < T ω → μ[J t | ↑F t] ω ≤ δ) →
            ∀ᵐ (ω : Ω) ∂μ, ENNReal.ofReal (X 0 ω - k) ≤ ENNReal.ofReal δ * μ⁻[fun ω => ↑(T ω) | ↑F 0] ω -/
#guard_msgs in
#check @ECRuntime.adapted_firstHit_conditionalRuntime_ge_threshold

example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
    let X : ℝ → ℕ → Unit → ℝ := fun x _ _ => x
    let T := fun x => hittingAfter (X x) (Set.Iic (0 : ℝ)) 0
    T 1 () = ⊤ ∧ T (-1) () = 0 ∧
      (∀ᵐ ω ∂μ, ENNReal.ofReal (X 1 0 ω) ≤
        μ⁻[fun ω => ENat.toENNReal (T 1 ω) | F 0] ω) ∧
      (∀ᵐ ω ∂μ, ENNReal.ofReal (X (-1) 0 ω) ≤
        μ⁻[fun ω => ENat.toENNReal (T (-1) ω) | F 0] ω) := by
  classical
  letI : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let X : ℝ → ℕ → Unit → ℝ := fun x _ _ => x
  let T := fun x => hittingAfter (X x) (Set.Iic (0 : ℝ)) 0
  have hconst (x : ℝ) : ∀ᵐ ω ∂μ, ENNReal.ofReal (X x 0 ω) ≤
      μ⁻[fun ω => ENat.toENNReal (T x ω) | F 0] ω := by
    have hX : StronglyAdapted F (X x) := fun _ => stronglyMeasurable_const
    have habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T x ω →
        μ⁻[fun ω => ENNReal.ofReal |X x (t+1) ω-X x t ω| | F t] ω ≤
          ((0 : ℝ≥0) : ℝ≥0∞) := by
      intro t
      simp only [X,sub_self,abs_zero,ENNReal.ofReal_zero]
      rw [condLExp_eq_self (F.le t) μ measurable_const]
      simp
    have hupper : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T x ω →
        μ[({ω | (t : WithTop ℕ) < T x ω}).indicator (X x t-X x (t+1)) | F t] ω ≤
          (1 : ℝ) := by
      intro t
      have hzero : ({ω | (t : WithTop ℕ) < T x ω}).indicator (X x t-X x (t+1)) =
          (0 : Unit → ℝ) := by ext ω; simp [X]
      rw [hzero]
      simp
    simpa only [sub_zero,ENNReal.ofReal_one,one_mul] using
      adapted_firstHit_conditionalRuntime_ge_threshold μ F (X x) hX 0 0 1
        (by norm_num) habs hupper
  have hnever : T 1 () = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro t _
    norm_num [X]
  have hzero : T (-1) () = 0 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 0) (by norm_num [X])
    · exact bot_le
  exact ⟨hnever,hzero,hconst 1,hconst (-1)⟩



/-- info: @edgeSubset_cyclic_exists_accepted_singleton_deletion : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    ∀ (penalty : ℝ) (x : BitString m),
      (edgeSubsetGraph ends x).Connected →
        ¬(edgeSubsetGraph ends x).IsAcyclic →
          ∃ i,
            x i = true ∧
              selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
                (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).Connected ∧
                  (∑ j, if selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} j = true then w j else 0) =
                      (∑ j, if x j = true then w j else 0) - w i ∧
                    edgeSubsetFitness ends w penalty x <
                      edgeSubsetFitness ends w penalty (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_cyclic_exists_accepted_singleton_deletion

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let x : BitString 3 := fun _ => true
    ∃ i : Fin 3,
      selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i} = mutateWithMask x {i} ∧
      (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i})).Connected ∧
      (∑ j : Fin 3, if selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i} j
        then (1 : ℝ) else 0) = 2 ∧
      edgeSubsetFitness ends (fun _ => 1) 100 x <
        edgeSubsetFitness ends (fun _ => 1) 100
          (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  obtain ⟨i,_hi,hsel,hc,hcost,hfit⟩ :=
    edgeSubset_cyclic_exists_accepted_singleton_deletion ends (fun _ => 1)
      (by intro i; norm_num) 100 x hconn hcycle
  refine ⟨i,hsel,hc,?_,hfit⟩
  convert hcost using 1
  norm_num [x]



/-- info: @edgeSubset_exists_tree_with_extra_deletion_surplus : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    ∀ (penalty : ℝ) (x : BitString m),
      (edgeSubsetGraph ends x).Connected →
        have C := fun z => ∑ j, if z j = true then w j else 0;
        ∃ t,
          (∀ (i : Fin m), t i = true → x i = true) ∧
            (edgeSubsetGraph ends t).IsTree ∧
              (∀ (i : Fin m),
                  x i = true →
                    t i = false →
                      selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
                        (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).Connected ∧
                          C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) = C x - w i) ∧
                ∑ i with x i = true ∧ t i = false,
                    (C x - C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})) =
                  C x - C t -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_tree_with_extra_deletion_surplus

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let x : BitString 3 := fun _ => true
    let C := fun z : BitString 3 => ∑ j, if z j then (1 : ℝ) else 0
    ∃ t : BitString 3, (edgeSubsetGraph ends t).IsTree ∧
      (∃ i : Fin 3, t i = false ∧
        C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}) = 2 ∧
        (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i})).Connected) ∧
      (∑ i ∈ (Finset.univ.filter (fun j : Fin 3 => x j = true ∧ t j = false)),
        (C x-C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}))) = 3-C t := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  let C := fun z : BitString 3 => ∑ j, if z j then (1 : ℝ) else 0
  obtain ⟨t,_hsub,ht,hdel,hsum⟩ :=
    edgeSubset_exists_tree_with_extra_deletion_surplus ends (fun _ => 1)
      (by intro i; norm_num) 100 x hconn
  have hex : ∃ i : Fin 3, t i = false := by
    by_contra hn
    have heq : t = x := by
      funext i
      cases hi : t i with
      | false => exact False.elim (hn ⟨i,hi⟩)
      | true => rfl
    exact hcycle (by rw [← heq]; exact ht.isAcyclic)
  obtain ⟨i,hi⟩ := hex
  have hd := hdel i (by rfl) hi
  have hcost : C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}) = C x-1 := hd.2.2
  have hcx : C x = 3 := by norm_num [C,x]
  refine ⟨t,ht,⟨i,hi,?_,hd.2.1⟩,?_⟩
  · rw [hcx] at hcost
    norm_num at hcost
    exact hcost
  · change (∑ i ∈ (Finset.univ.filter (fun j : Fin 3 => x j = true ∧ t j = false)),
        (C x-C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}))) = 3-C t
    change (∑ i ∈ (Finset.univ.filter (fun j : Fin 3 => x j = true ∧ t j = false)),
        (C x-C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}))) = C x-C t at hsum
    simpa only [hcx] using hsum



/-- info: @edgeSubset_tree_exists_pair_exchange : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (t o : BitString m),
        (edgeSubsetGraph ends t).IsTree →
          (edgeSubsetGraph ends o).Connected →
            ∀ (i : Fin m),
              t i = true →
                o i = false →
                  ∃ j, o j = true ∧ t j = false ∧ j ≠ i ∧ (edgeSubsetGraph ends (mutateWithMask t {i, j})).IsTree -/
#guard_msgs in
#check @ECRuntime.edgeSubset_tree_exists_pair_exchange

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun k => (k,k+1)
    let t : BitString 3 := fun k => decide (k ≠ 2)
    let o : BitString 3 := fun k => decide (k ≠ 0)
    (edgeSubsetGraph ends (mutateWithMask t {0,2})).IsTree ∧
      mutateWithMask t {0,2} = o := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun k => (k,k+1)
  let t : BitString 3 := fun k => decide (k ≠ 2)
  let o : BitString 3 := fun k => decide (k ≠ 0)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hTconn : (edgeSubsetGraph ends t).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨1,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends t).Adj 1 0 by
        norm_num [edgeSubsetGraph,ends,t,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends t).Adj 1 2 by
        norm_num [edgeSubsetGraph,ends,t,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends t).edgeFinset =
      {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,t,Fin.exists_fin_succ] <;> decide
  have ht : (edgeSubsetGraph ends t).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hTconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin]
    norm_num [show s((0 : Fin 3),1) ≠ s((1 : Fin 3),2) from by decide]
  have ho : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
  obtain ⟨j,_hoj,htj,_hne,hresult⟩ :=
    edgeSubset_tree_exists_pair_exchange ends hends hnoloop t o ht ho 0 (by decide) (by decide)
  have hj : j = 2 := by simpa [t] using htj
  subst j
  refine ⟨hresult,?_⟩
  funext k
  fin_cases k <;> decide



/-- info: @edgeSubset_selected_connected_cost_le : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (x : BitString m),
          (edgeSubsetGraph ends x).Connected →
            ∀ (mask : MutationMask m),
              (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask)).Connected ∧
                (∑ i, if selectedAfterMask (edgeSubsetFitness ends w penalty) x mask i = true then w i else 0) ≤
                  ∑ i, if x i = true then w i else 0 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_selected_connected_cost_le


/-- info: @uniformTwoBitLaw : {m : ℕ} → 2 ≤ m → StaticUnaryUnbiasedMutation m -/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw


/-- info: @uniformTwoBitLaw_weight : ∀ {m : ℕ} (hm : 2 ≤ m) (M : MutationMask m),
  (uniformTwoBitLaw hm).weight M = if Finset.card M = 2 then 2 / (↑m * (↑m - 1)) else 0 -/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let x : BitString 3 := fun _ => true
    (∀ mask : MutationMask 3,
      (edgeSubsetGraph ends
        (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x mask)).Connected ∧
      (∑ j : Fin 3, if selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x mask j
        then (1 : ℝ) else 0) ≤ 3) ∧
    (∃ i : Fin 3, (∑ j : Fin 3,
      if selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i} j
        then (1 : ℝ) else 0) = 2) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  constructor
  · intro mask
    have h := edgeSubset_selected_connected_cost_le ends (fun _ => 1)
      (by intro i; norm_num) 100 (by norm_num) x hconn mask
    refine ⟨h.1,?_⟩
    convert h.2 using 1
    norm_num [x]
  · obtain ⟨i,_hi,_hsel,_hc,hcost,_hfit⟩ :=
      edgeSubset_cyclic_exists_accepted_singleton_deletion ends (fun _ => 1)
        (by intro i; norm_num) 100 x hconn hcycle
    refine ⟨i,?_⟩
    convert hcost using 1
    norm_num [x]

example :
    let law := uniformTwoBitLaw (m := 3) (by decide)
    law.weight ({0,1} : MutationMask 3) = (1/3 : ℝ) ∧
      law.weight ({0} : MutationMask 3) = 0 ∧
      (∀ M : MutationMask 3, law.weight M ≠ 0 → M.card = 2) := by
  classical
  have hc : ({0,1} : MutationMask 3).card = 2 := Finset.card_pair (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [uniformTwoBitLaw_weight,if_pos hc]
    norm_num
  · simp [uniformTwoBitLaw_weight]
  · intro M hM
    by_contra hc
    exact hM (by simp [uniformTwoBitLaw_weight,hc])



/-- info: @edgeSubset_selected_tree_of_zero_or_pair : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  ∀ (mask : MutationMask m),
                    Finset.card mask = 0 ∨ Finset.card mask = 2 →
                      (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask)).IsTree -/
#guard_msgs in
#check @ECRuntime.edgeSubset_selected_tree_of_zero_or_pair


/-- info: @edgeSubset_exists_minimum_connected_tree : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    (edgeSubsetGraph ends fun x => true).Connected →
      ∃ o,
        (edgeSubsetGraph ends o).IsTree ∧
          ∀ (x : BitString m),
            (edgeSubsetGraph ends x).Connected →
              (∑ i, if o i = true then w i else 0) ≤ ∑ i, if x i = true then w i else 0 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_minimum_connected_tree

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let law := uniformTwoBitLaw (m := 6) (by decide)
    law.weight ({0,1} : MutationMask 6) = (1/15 : ℝ) ∧
      ∀ M : MutationMask 6, law.weight M ≠ 0 →
        (edgeSubsetGraph ends
          (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x M)).IsTree := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  constructor
  · have hc : ({0,1} : MutationMask 6).card = 2 := Finset.card_pair (by decide)
    rw [uniformTwoBitLaw_weight,if_pos hc]
    norm_num
  · intro M hM
    have htwo : M.card = 2 := by
      by_contra hn
      exact hM (by simp [uniformTwoBitLaw_weight,hn])
    exact edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop
      (fun _ => 1) (by intro i; norm_num) 100 (by norm_num) x hx M (Or.inr htwo)

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let C := fun z : BitString 3 => ∑ j, if z j then (1 : ℝ) else 0
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
      ∀ z : BitString 3, (edgeSubsetGraph ends z).Connected → C o ≤ C z := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  let C := fun z : BitString 3 => ∑ j, if z j then (1 : ℝ) else 0
  obtain ⟨o,ho,hmin⟩ := edgeSubset_exists_minimum_connected_tree ends
    (fun _ => 1) (by intro i; norm_num) hconn
  obtain ⟨i,_hi,_hsel,hy,hcost,_hfit⟩ :=
    edgeSubset_cyclic_exists_accepted_singleton_deletion ends (fun _ => 1)
      (by intro i; norm_num) 100 x hconn hcycle
  have hc : C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}) = 2 := by
    convert hcost using 1
    norm_num [x]
  have hbound := hmin _ hy
  change C o ≤ C (selectedAfterMask (edgeSubsetFitness ends (fun _ => 1) 100) x {i}) at hbound
  rw [hc] at hbound
  exact ⟨o,ho,hbound,hmin⟩



/-- info: @edgeSubset_twoBit_finiteHorizon_tree_target_eq : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (hm : 2 ≤ m) (L : ℝ) (t : ℕ) (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  finiteHorizonRuntime ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                      {z | (∑ i, if z i = true then w i else 0) ≤ L} t x =
                    finiteHorizonRuntime ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                      {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i = true then w i else 0) ≤ L} t x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_finiteHorizon_tree_target_eq


/-- info: @edgeSubset_twoBit_runtimeSup_tree_target_eq : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (hm : 2 ≤ m) (L : ℝ) (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  runtimeSup ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                      {z | (∑ i, if z i = true then w i else 0) ≤ L} x =
                    runtimeSup ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                      {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i = true then w i else 0) ≤ L} x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_runtimeSup_tree_target_eq

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let w : Fin 6 → ℝ := fun i => if i.val = 0 then 2 else 1
    let P := (uniformTwoBitLaw (m := 6) (by decide)).transition
      (edgeSubsetFitness ends w 100)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    C x = 4 ∧
      finiteHorizonRuntime P {z | C z ≤ 3} 5 x =
        finiteHorizonRuntime P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 3} 5 x ∧
      runtimeSup P {z | C z ≤ 3} x =
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 3} x := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let w : Fin 6 → ℝ := fun i => if i.val = 0 then 2 else 1
  have hw : ∀ i, 0 < w i := by
    intro i
    simp only [w]
    split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by
    norm_num [w,Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩
  · change (∑ i : Fin 6, if x i then w i else 0) = 4
    simp only [Fin.sum_univ_succ]
    norm_num [w,x]
    change (2 : ℝ)+(1+1) = 4
    norm_num
  · exact edgeSubset_twoBit_finiteHorizon_tree_target_eq ends hends hnoloop
      w hw 100 hp (by decide) 3 5 x hx
  · exact edgeSubset_twoBit_runtimeSup_tree_target_eq ends hends hnoloop
      w hw 100 hp (by decide) 3 x hx



/-- info: @tree_exchange_neighborhood_card_le : ∀ {V : Type u_1} [inst : Fintype V] (T O : SimpleGraph V),
  T.IsTree →
    O.Connected →
      ∀ D ⊆ T.edgeFinset \ O.edgeFinset,
        D.card ≤
          {f ∈ O.edgeFinset \ T.edgeFinset | ∃ e ∈ D, (T.deleteEdges {e} ⊔ SimpleGraph.fromEdgeSet {f}).IsTree}.card -/
#guard_msgs in
#check @ECRuntime.tree_exchange_neighborhood_card_le


/-- info: @tree_exists_injective_exchange : ∀ {V : Type u_1} [inst : Fintype V] (T O : SimpleGraph V),
  T.IsTree →
    O.Connected →
      ∃ f,
        Function.Injective f ∧
          ∀ (e : ↥(T.edgeFinset \ O.edgeFinset)),
            f e ∈ O.edgeSet ∧ f e ∉ T.edgeSet ∧ (T.deleteEdges {↑e} ⊔ SimpleGraph.fromEdgeSet {f e}).IsTree -/
#guard_msgs in
#check @ECRuntime.tree_exists_injective_exchange

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
    let T := edgeSubsetGraph ends x
    let O := edgeSubsetGraph ends o
    let D : Finset (Sym2 (Fin 4)) := {s(0,1),s(0,3)}
    ((O.edgeFinset \ T.edgeFinset).filter (fun f =>
      ∃ e ∈ D, ((T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree)).card = 2 ∧
      ∃ f : {e // e ∈ T.edgeFinset \ O.edgeFinset} → Sym2 (Fin 4),
        Function.Injective f ∧ ∀ e,
          f e ∈ O.edgeSet ∧ f e ∉ T.edgeSet ∧
            ((T.deleteEdges {e.val}) ⊔ SimpleGraph.fromEdgeSet {f e}).IsTree := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  have hOfin : (edgeSubsetGraph ends o).edgeFinset =
      {s((0 : Fin 4),2),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,o,Fin.exists_fin_succ]
    all_goals decide
  let D : Finset (Sym2 (Fin 4)) := {s(0,1),s(0,3)}
  have hD : D ⊆ (edgeSubsetGraph ends x).edgeFinset \ (edgeSubsetGraph ends o).edgeFinset := by
    rw [hfin,hOfin]
    decide
  have hDc : D.card = 2 := by decide
  have hOc : ((edgeSubsetGraph ends o).edgeFinset \ (edgeSubsetGraph ends x).edgeFinset).card = 2 := by
    rw [hfin,hOfin]
    decide
  constructor
  · have hlo := tree_exchange_neighborhood_card_le _ _ hx hO D (by
      intro e he
      simpa only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset] using hD he)
    have hup := Finset.card_filter_le (s := (edgeSubsetGraph ends o).edgeFinset \
      (edgeSubsetGraph ends x).edgeFinset)
      (p := fun f => ∃ e ∈ D,
        (((edgeSubsetGraph ends x).deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree)
    rw [hDc] at hlo
    rw [hOc] at hup
    apply Nat.le_antisymm hup
    convert hlo using 1
    congr 1
    ext f
    simp only [Finset.mem_filter,Finset.mem_sdiff,SimpleGraph.mem_edgeFinset]
  · obtain ⟨f,hf,hgood⟩ := tree_exists_injective_exchange _ _ hx hO
    let g : {e // e ∈ (edgeSubsetGraph ends x).edgeFinset \
        (edgeSubsetGraph ends o).edgeFinset} → Sym2 (Fin 4) := fun e =>
      f ⟨e.val,by
        simpa only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset] using e.property⟩
    refine ⟨g,?_,?_⟩
    · intro a b hab
      have heq := hf hab
      have hv := congrArg Subtype.val heq
      exact Subtype.ext hv
    · intro e
      exact hgood ⟨e.val,by
        simpa only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset] using e.property⟩



/-- info: @edgeSubset_tree_exists_injective_pair_exchange : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (t o : BitString m),
        (edgeSubsetGraph ends t).IsTree →
          (edgeSubsetGraph ends o).Connected →
            ∃ σ,
              Function.Injective σ ∧
                (Function.Injective fun i => {↑i, σ i}) ∧
                  ∀ (i : { i // t i = true ∧ o i = false }),
                    o (σ i) = true ∧ t (σ i) = false ∧ (edgeSubsetGraph ends (mutateWithMask t {↑i, σ i})).IsTree -/
#guard_msgs in
#check @ECRuntime.edgeSubset_tree_exists_injective_pair_exchange


/-- info: @edgeSubset_tree_exists_covering_selected_pair_gains : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (t o : BitString m),
        (edgeSubsetGraph ends t).IsTree →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 ≤ w i) →
                ∀ (penalty : ℝ),
                  ∃ σ,
                    Function.Injective σ ∧
                      (Function.Injective fun i => {↑i, σ i}) ∧
                        (∀ (i : { i // t i = true ∧ o i = false }),
                            o (σ i) = true ∧
                              t (σ i) = false ∧ (edgeSubsetGraph ends (mutateWithMask t {↑i, σ i})).IsTree) ∧
                          ∑ i,
                              ((∑ k, if t k = true then w k else 0) -
                                ∑ k,
                                  if selectedAfterMask (edgeSubsetFitness ends w penalty) t {↑i, σ i} k = true then w k
                                  else 0) ≥
                            (∑ k, if t k = true then w k else 0) - ∑ k, if o k = true then w k else 0 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_tree_exists_covering_selected_pair_gains

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    C x = 5 ∧ C o = 3 ∧
      (∃ σ : {i : Fin 6 // x i = true ∧ o i = false} → Fin 6,
      Function.Injective σ ∧
      Function.Injective (fun i => ({i.val,σ i} : MutationMask 6)) ∧
      (∀ i, o (σ i) = true ∧ x (σ i) = false ∧
        (edgeSubsetGraph ends (mutateWithMask x {i.val,σ i})).IsTree)) ∧
      (∃ σ : {i : Fin 6 // x i = true ∧ o i = false} → Fin 6,
      Function.Injective σ ∧
      Function.Injective (fun i => ({i.val,σ i} : MutationMask 6)) ∧
      (∀ i, o (σ i) = true ∧ x (σ i) = false ∧
        (edgeSubsetGraph ends (mutateWithMask x {i.val,σ i})).IsTree) ∧
        (∑ i, (C x-C (selectedAfterMask (edgeSubsetFitness ends w 100) x {i.val,σ i}))) ≥ 2) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,o]
  refine ⟨hcx,hco,?_,?_⟩
  · exact edgeSubset_tree_exists_injective_pair_exchange ends hends hnoloop x o hx hO
  · obtain ⟨σ,hσ,hm,hp,hgain⟩ :=
      edgeSubset_tree_exists_covering_selected_pair_gains ends hends hnoloop x o hx hO w hw 100
    refine ⟨σ,hσ,hm,hp,?_⟩
    change (∑ i : {j : Fin 6 // x j = true ∧ o j = false},
      (C x - C (selectedAfterMask (edgeSubsetFitness ends w 100) x
        ({i.val,σ i} : MutationMask 6)))) ≥ C x - C o at hgain
    change (∑ i : {j : Fin 6 // x j = true ∧ o j = false},
      (C x - C (selectedAfterMask (edgeSubsetFitness ends w 100) x
        ({i.val,σ i} : MutationMask 6)))) ≥ 2
    have hn : C x - C o = (2 : ℝ) := by rw [hcx,hco]; norm_num
    rw [hn] at hgain
    exact hgain



/-- info: @edgeSubset_twoBit_weight_drift_ge : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (t o : BitString m),
        (edgeSubsetGraph ends t).IsTree →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 ≤ w i) →
                ∀ (penalty : ℝ),
                  ∑ i, w i < penalty →
                    ∀ (hm : 2 ≤ m),
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      2 / (↑m * (↑m - 1)) * (C t - C o) ≤
                        C t -
                          expectedValueAfter ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty)) C t -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_weight_drift_ge


/-- info: @edgeSubset_pair_raw_query_target_iff_selected : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  ∀ L < ∑ i, if x i = true then w i else 0,
                    ∀ (mask : MutationMask m),
                      Finset.card mask = 2 →
                        have C := fun z => ∑ i, if z i = true then w i else 0;
                        have child := mutateWithMask x mask;
                        C (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask) ≤ L ↔
                          (edgeSubsetGraph ends child).IsTree ∧ C child ≤ L -/
#guard_msgs in
#check @ECRuntime.edgeSubset_pair_raw_query_target_iff_selected


/-- info: @edgeSubset_exists_minimum_tree_attainable_thresholds : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    (edgeSubsetGraph ends fun x => true).Connected →
      have C := fun x => ∑ i, if x i = true then w i else 0;
      ∃ o,
        (edgeSubsetGraph ends o).IsTree ∧
          (∀ (x : BitString m), (edgeSubsetGraph ends x).Connected → C o ≤ C x) ∧
            ∀ (k : ℝ),
              0 ≤ k →
                (∀ (x : BitString m), (edgeSubsetGraph ends x).IsTree → C x - C o ≤ k) ∨
                  ∃ a,
                    k < a ∧
                      (∃ x, (edgeSubsetGraph ends x).IsTree ∧ C x - C o = a) ∧
                        ∀ (x : BitString m), (edgeSubsetGraph ends x).IsTree → (C x - C o ≤ k ↔ C x - C o < a) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_minimum_tree_attainable_thresholds

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    (2/15 : ℝ) ≤ C x - expectedValueAfter
      ((uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)) C x ∧
      (∀ M : MutationMask 6, M.card = 2 →
        (C (selectedAfterMask (edgeSubsetFitness ends w 100) x M) ≤ 4 ↔
          (edgeSubsetGraph ends (mutateWithMask x M)).IsTree ∧ C (mutateWithMask x M) ≤ 4)) ∧
      ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
        (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧
        ∃ a : ℝ, 0 < a ∧
          (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C opt = a) ∧
          ∀ z, (edgeSubsetGraph ends z).IsTree →
            (C z-C opt ≤ 0 ↔ C z-C opt < a) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,o]
  have hwpos : ∀ k, 0 < w k := by
    intro k
    simp only [w]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  refine ⟨?_,?_,?_⟩
  · have hd := edgeSubset_twoBit_weight_drift_ge ends hends hnoloop x o hx hO w hw 100 hp (by decide)
    change (2/((6 : ℝ)*(6-1)))*(C x-C o) ≤ C x-expectedValueAfter
      ((uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)) C x at hd
    have he : C x-C o = (2 : ℝ) := by rw [hcx,hco]; norm_num
    rw [he] at hd
    have hq : (2/((6 : ℝ)*(6-1)))*(2 : ℝ) = 2/15 := by norm_num
    rw [hq] at hd
    exact hd
  · intro M hM
    exact edgeSubset_pair_raw_query_target_iff_selected ends hends hnoloop w hwpos
      100 hp x hx 4 (by change (4 : ℝ) < C x; rw [hcx]; norm_num) M hM
  · have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
      apply hO.mono
      intro u v huv
      rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
      exact ⟨⟨i,rfl,he⟩,hne⟩
    obtain ⟨opt,hop,hmin,hthreshold⟩ :=
      edgeSubset_exists_minimum_tree_attainable_thresholds ends w hwpos hambient
    rcases hthreshold 0 (by norm_num) with hall | ⟨a,ha,hattain,hequiv⟩
    · have hb := hall x hx
      have hu := hmin o hO
      change C x-C opt ≤ 0 at hb
      change C opt ≤ C o at hu
      rw [hcx] at hb
      rw [hco] at hu
      linarith only [hb,hu]
    · exact ⟨opt,hop,hmin,a,ha,hattain,hequiv⟩

example :
    let ends : Fin 0 → Fin 1 × Fin 1 := Fin.elim0
    let C := fun x : BitString 0 => ∑ i, if x i then (1 : ℝ) else 0
    ∃ o : BitString 0, (edgeSubsetGraph ends o).IsTree ∧
      ∀ x, (edgeSubsetGraph ends x).IsTree → C x-C o ≤ 0 := by
  classical
  let ends : Fin 0 → Fin 1 × Fin 1 := Fin.elim0
  let C := fun x : BitString 0 => ∑ i, if x i then (1 : ℝ) else 0
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    exact SimpleGraph.Reachable.refl _
  obtain ⟨o,ho,_hmin,hthreshold⟩ :=
    edgeSubset_exists_minimum_tree_attainable_thresholds ends (fun _ => 1)
      (by intro i; norm_num) hambient
  rcases hthreshold 0 (by norm_num) with hall | ⟨a,ha,⟨z,_hz,hcost⟩,_hequiv⟩
  · exact ⟨o,ho,hall⟩
  · have ha0 : a = 0 := by simpa [C] using hcost.symm
    rw [ha0] at ha
    exact False.elim (lt_irrefl _ ha)



/-- info: @edgeSubset_twoBit_exists_tree_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  have P := (uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty);
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∀ (k : ℝ),
                          0 ≤ k →
                            (∀ (x : BitString m),
                                (edgeSubsetGraph ends x).IsTree →
                                  runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + k} x = 0) ∨
                              ∃ a,
                                k < a ∧
                                  (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z - C o = a) ∧
                                    ∀ (x : BitString m),
                                      (edgeSubsetGraph ends x).IsTree →
                                        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + k} x ≤
                                          ENNReal.ofReal
                                            (if C x - C o ≤ k then 0
                                            else ↑m * (↑m - 1) / 2 * (1 + Real.log ((C x - C o) / a))) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_exists_tree_runtime_bound

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let P := (uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)
    ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      1 ≤ runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ≠ ⊤ ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} opt = 0 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,o]
  let P := (uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)
  have hwpos : ∀ k, 0 < w k := by
    intro k
    simp only [w]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hO.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  obtain ⟨opt,hop,hmin,hbounds⟩ := edgeSubset_twoBit_exists_tree_runtime_bound
    ends hends hnoloop w hwpos 100 hp (by decide) hambient
  let T : Set (BitString 6) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt}
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hn : x ∉ T := by
    intro h
    have hh : C x ≤ C opt := h.2
    rw [hcx] at hh
    linarith only [hh,hu]
  have hone : finiteHorizonRuntime P T 1 x = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem P T 0 x hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup P T x := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup P T 1 x
    rw [hone] at h
    simpa using h
  have hzopt : runtimeSup P T opt = 0 := by
    have hzero : ∀ N, finiteHorizonRuntime P T N opt = 0 := by
      intro N
      cases N with
      | zero => rfl
      | succ N => exact finiteHorizonRuntime_succ_of_mem _ _ N opt ⟨hop,le_rfl⟩
    unfold runtimeSup
    simp only [hzero,ENNReal.ofReal_zero,iSup_const]
  have hfinite : runtimeSup P T x ≠ ⊤ := by
    rcases hbounds 0 (by norm_num) with hall | ⟨a,_ha,_hatt,hbound⟩
    · have hz : runtimeSup P T x = 0 := by simpa only [add_zero] using hall x hx
      rw [hz] at hlo
      norm_num at hlo
    · have hb := hbound x hx
      have hb' : runtimeSup P T x ≤ ENNReal.ofReal
          (if C x-C opt ≤ 0 then 0 else (6*(6-1)/2 : ℝ)*(1+Real.log ((C x-C opt)/a))) := by
        simpa only [add_zero,Nat.cast_ofNat] using hb
      exact ne_top_of_le_ne_top (by simp) hb'
  exact ⟨opt,hop,hmin,hu,hlo,hfinite,hzopt⟩



/-- info: @edgeSubset_twoBit_queryTransition : {V : Type u_1} →
  {m : ℕ} → (Fin m → V × V) → (Fin m → ℝ) → ℝ → 2 ≤ m → TransitionMatrix (BitString m × BitString m) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_queryTransition


/-- info: @edgeSubset_twoBit_queryTransition_stochastic : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
  (penalty : ℝ) (hm : 2 ≤ m), IsStochastic (edgeSubset_twoBit_queryTransition ends w penalty hm) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_queryTransition_stochastic


/-- info: @edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (hm : 2 ≤ m) (L : ℝ) (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  runtimeSup (edgeSubset_twoBit_queryTransition ends w penalty hm)
                      {a | (edgeSubsetGraph ends a.2).IsTree ∧ (∑ i, if a.2 i = true then w i else 0) ≤ L} (x, x) =
                    runtimeSup ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                      {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i = true then w i else 0) ≤ L} x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq


/-- info: @edgeSubset_twoBit_rawQuery_evaluationMean_eq : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (hm : 2 ≤ m) (L : ℝ) (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  ∫⁻ (path : ℕ → BitString m × BitString m),
                      transitionTrajectoryFirstHittingTime
                          {a | (edgeSubsetGraph ends a.2).IsTree ∧ (∑ i, if a.2 i = true then w i else 0) ≤ L} (x, x)
                          path +
                        1 ∂transitionTrajectoryMeasure (edgeSubset_twoBit_queryTransition ends w penalty hm) ⋯ (x, x) =
                    runtimeSup ((uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty))
                        {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i = true then w i else 0) ≤ L} x +
                      1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_rawQuery_evaluationMean_eq


/-- info: @edgeSubset_exists_initial_weight_envelope : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 ≤ w i) →
          0 < m →
            ∃ wmax,
              (∃ i, w i = wmax) ∧
                (∀ (i : Fin m), w i ≤ wmax) ∧
                  ∀ (x : BitString m),
                    (edgeSubsetGraph ends x).IsTree →
                      ∀ (o : BitString m),
                        ((∑ i, if x i = true then w i else 0) - ∑ i, if o i = true then w i else 0) ≤
                          ↑(Nat.card V - 1) * wmax -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_initial_weight_envelope

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let F := edgeSubsetFitness ends w 100
    let y := mutateWithMask x ({0,1} : MutationMask 6)
    let J := edgeSubset_twoBit_queryTransition ends w 100 (by decide)
    let P := (uniformTwoBitLaw (m := 6) (by decide)).transition F
    C y = 2 ∧ ¬ (edgeSubsetGraph ends y).IsTree ∧
      (1/15 : ℝ) ≤ J (x,x) (x,y) ∧
      (∀ L : ℝ, runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ L} (x,x) =
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ L} x) ∧
      (∀ L : ℝ,
        (∫⁻ path : ℕ → (BitString 6 × BitString 6),
          transitionTrajectoryFirstHittingTime
            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ L} (x,x) path + 1
          ∂transitionTrajectoryMeasure J
            (edgeSubset_twoBit_queryTransition_stochastic ends w 100 (by decide)) (x,x)) =
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ L} x + 1) ∧
      ((∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ 100} (x,x) path + 1
        ∂transitionTrajectoryMeasure J
          (edgeSubset_twoBit_queryTransition_stochastic ends w 100 (by decide)) (x,x)) = 1) ∧
      ∃ wmax : ℝ, wmax = 2 ∧ (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ z : BitString 6, (edgeSubsetGraph ends z).IsTree →
          ∀ o : BitString 6, C z-C o ≤ 6 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  let F := edgeSubsetFitness ends w 100
  let M : MutationMask 6 := {0,1}
  let y := mutateWithMask x M
  let law := uniformTwoBitLaw (m := 6) (by decide)
  let J := edgeSubset_twoBit_queryTransition ends w 100 (by decide)
  let P := law.transition F
  have hw : ∀ k, 0 < w k := by
    intro k
    simp only [w]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have hM : M.card = 2 := by decide
  have hy : y = (fun k : Fin 6 => decide (k.val = 2)) := by
    funext k
    fin_cases k <;> decide
  have hycost : C y = 2 := by
    change (∑ k : Fin 6, if y k then w k else 0) = 2
    rw [hy]
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have hyfin : (edgeSubsetGraph ends y).edgeFinset = {s((0 : Fin 4),3)} := by
    rw [hy]
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,Fin.exists_fin_succ]
    all_goals decide
  have hynot : ¬ (edgeSubsetGraph ends y).IsTree := by
    intro ht
    have hc := ht.card_edgeFinset
    rw [hyfin] at hc
    norm_num at hc
  have hsel : selectedAfterMask F x M = x := by
    have ht := edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop w hw 100 hp
      x hx M (Or.inr hM)
    by_cases ha : Accepts F x y
    · have he : selectedAfterMask F x M = y := elitistSelect_of_accepts F x y ha
      rw [he] at ht
      exact False.elim (hynot ht)
    · exact elitistSelect_of_rejects F x y ha
  have hrow : (1/15 : ℝ) ≤ J (x,x) (x,y) := by
    let f := fun N : MutationMask 6 =>
      if (selectedAfterMask F x N,mutateWithMask x N) = (x,y) then law.weight N else 0
    have hf (N : MutationMask 6) : 0 ≤ f N := by
      dsimp only [f]
      split_ifs
      · exact law.weight_nonneg N
      · exact le_rfl
    have hs := Finset.single_le_sum (s := Finset.univ) (f := f)
      (fun N _ => hf N) (Finset.mem_univ M)
    have he : (selectedAfterMask F x M,mutateWithMask x M) = (x,y) := Prod.ext hsel rfl
    have hweight : law.weight M = (1/15 : ℝ) := by
      rw [uniformTwoBitLaw_weight,if_pos hM]
      norm_num
    have hterm : f M = (1/15 : ℝ) := by
      dsimp only [f]
      rw [if_pos he,hweight]
    rw [hterm] at hs
    exact hs
  refine ⟨hycost,hynot,hrow,?_,?_,?_,?_⟩
  · intro L
    exact edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq ends hends hnoloop
      w hw 100 hp (by decide) L x hx
  · intro L
    exact edgeSubset_twoBit_rawQuery_evaluationMean_eq ends hends hnoloop
      w hw 100 hp (by decide) L x hx
  · have hcx : C x = 5 := by
      change (∑ k : Fin 6, if x k then w k else 0) = 5
      simp only [Fin.sum_univ_succ]
      norm_num [w,x]
    have hxmem : x ∈ {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 100} :=
      ⟨hx,by rw [hcx]; norm_num⟩
    have hrun0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 100} x = 0 := by
      have hzero : ∀ N, finiteHorizonRuntime P
          {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 100} N x = 0 := by
        intro N
        cases N with
        | zero => rfl
        | succ N => exact finiteHorizonRuntime_succ_of_mem _ _ N x hxmem
      unfold runtimeSup
      simp only [hzero,ENNReal.ofReal_zero,iSup_const]
    have he := edgeSubset_twoBit_rawQuery_evaluationMean_eq ends hends hnoloop
      w hw 100 hp (by decide) 100 x hx
    change _ = runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ 100} x+1 at he
    simpa only [hrun0,zero_add] using he
  · obtain ⟨wmax,hatt,hmax,hbound⟩ := edgeSubset_exists_initial_weight_envelope
      ends hends hnoloop w (fun k => (hw k).le) (by decide)
    have hu : wmax ≤ 2 := by
      obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w]
      split_ifs <;> norm_num
    have hl : 2 ≤ wmax := by
      have h := hmax (0 : Fin 6)
      norm_num [w] at h
      exact h
    have heq : wmax = 2 := le_antisymm hu hl
    have hcoef : ((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax = 6 := by
      rw [Nat.card_eq_fintype_card,heq]
      norm_num
    rw [hcoef] at hbound
    exact ⟨wmax,heq,hatt,hmax,hbound⟩



/-- info: @edgeSubset_twoBit_integer_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have w := fun i => ↑(W i);
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  have P := (uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty);
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∃ wmax,
                          (∃ i, w i = wmax) ∧
                            (∀ (i : Fin m), w i ≤ wmax) ∧
                              have B := ↑(Nat.card V - 1) * wmax;
                              have R := fun k x =>
                                if C x - C o ≤ ↑k then 0 else ↑m * (↑m - 1) / 2 * (1 + Real.log (B / (↑k + 1)));
                              ∀ (k : ℕ) (x : BitString m),
                                (edgeSubsetGraph ends x).IsTree →
                                  runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                      ENNReal.ofReal (R k x) ∧
                                    ∫⁻ (path : ℕ → BitString m × BitString m),
                                        transitionTrajectoryFirstHittingTime
                                            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) path +
                                          1 ∂transitionTrajectoryMeasure
                                          (edgeSubset_twoBit_queryTransition ends w penalty hm) ⋯ (x, x) ≤
                                      ENNReal.ofReal (R k x) + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoBit_integer_query_runtime_bound

example :
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let P := (uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)
    ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      1 ≤ runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ≤
        ENNReal.ofReal ((15 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C opt} (x,x) path + 1
        ∂transitionTrajectoryMeasure (edgeSubset_twoBit_queryTransition ends w 100 (by decide))
          (edgeSubset_twoBit_queryTransition_stochastic ends w 100 (by decide)) (x,x)) ≤
        ENNReal.ofReal ((15 : ℝ)*(1+Real.log 6))+1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let P := (uniformTwoBitLaw (m := 6) (by decide)).transition (edgeSubsetFitness ends w 100)
  have hw : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ i, (W i : ℝ)) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [W]
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,o]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hO.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ := edgeSubset_twoBit_integer_query_runtime_bound
    ends hends hnoloop W hw 100 hp (by decide) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  have h0 := hbounds 0 x hx
  have hphase := h0.1
  have heval := h0.2
  simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat] at hphase heval
  let r : ℝ := if C x-C opt ≤ (0 : ℝ) then 0 else
    (6*(6-1)/2 : ℝ)*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/(0+1)))
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ≤
    ENNReal.ofReal r at hphase
  change _ ≤ ENNReal.ofReal r+1 at heval
  have hr : r = (15 : ℝ)*(1+Real.log 6) := by
    dsimp only [r]
    rw [if_neg hactive,hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at hphase heval
  let T : Set (BitString 6) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt}
  have hn : x ∉ T := by
    intro h
    have hh : C x ≤ C opt := h.2
    rw [hcx] at hh
    linarith only [hh,hu]
  have hone : finiteHorizonRuntime P T 1 x = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem P T 0 x hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup P T x := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup P T 1 x
    rw [hone] at h
    simpa using h
  exact ⟨opt,hop,hmin,hu,hlo,hphase,heval⟩




/-- info: @edgeSubset_connected_exists_covering_selected_gains : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (x o : BitString m),
        (edgeSubsetGraph ends x).Connected →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 < w i) →
                ∀ (penalty : ℝ),
                  have C := fun z => ∑ k, if z k = true then w k else 0;
                  ∃ S,
                    (∀ M ∈ S,
                        (Finset.card M = 1 ∨ Finset.card M = 2) ∧
                          (edgeSubsetGraph ends (mutateWithMask x M)).Connected) ∧
                      C x - C o ≤ ∑ M ∈ S, (C x - C (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_connected_exists_covering_selected_gains

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 4)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    ∃ S : Finset (MutationMask 6),
      (∀ M ∈ S, (M.card = 1 ∨ M.card = 2) ∧
        (edgeSubsetGraph ends (mutateWithMask x M)).Connected) ∧
      (3 : ℝ) ≤ ∑ M ∈ S, (C x-C (selectedAfterMask (edgeSubsetFitness ends w 100) x M)) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 4)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable

  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 6 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,o]
  obtain ⟨S,hS,hgain⟩ :=
    edgeSubset_connected_exists_covering_selected_gains ends hends hnoloop x o hconn hO w hw 100
  refine ⟨S,hS,?_⟩
  change C x-C o ≤ ∑ M ∈ S, (C x-C (selectedAfterMask (edgeSubsetFitness ends w 100) x M)) at hgain
  have hdiff : C x-C o = (3 : ℝ) := by rw [hcx,hco]; norm_num
  rw [hdiff] at hgain
  exact hgain




/-- info: @edgeSubset_connected_weight_drift_ge : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (x o : BitString m),
        (edgeSubsetGraph ends x).Connected →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 < w i) →
                ∀ (penalty : ℝ),
                  ∑ i, w i < penalty →
                    ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                      i ≠ j →
                        have C := fun z => ∑ k, if z k = true then w k else 0;
                        have δ := min (law.weight {i}) (law.weight {i, j});
                        δ * (C x - C o) ≤
                          C x - expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_connected_weight_drift_ge


/-- info: @edgeSubset_exists_connected_optimum_target_gaps : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    (edgeSubsetGraph ends fun x => true).Connected →
      have C := fun x => ∑ i, if x i = true then w i else 0;
      ∃ o,
        (edgeSubsetGraph ends o).IsTree ∧
          (∀ (x : BitString m), (edgeSubsetGraph ends x).Connected → C o ≤ C x) ∧
            (∀ (x : BitString m),
                (edgeSubsetGraph ends x).Connected → (C x - C o ≤ 0 ↔ (edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o)) ∧
              ∀ (k : ℝ),
                (∀ (x : BitString m), (edgeSubsetGraph ends x).Connected → C x - C o ≤ k) ∨
                  ∃ a,
                    k < a ∧
                      (∃ x, (edgeSubsetGraph ends x).Connected ∧ C x - C o = a) ∧
                        ∀ (x : BitString m), (edgeSubsetGraph ends x).Connected → (C x - C o ≤ k ↔ C x - C o < a) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_connected_optimum_target_gaps

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 4)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
    let δ := min (law.weight {(0 : Fin 6)}) (law.weight {(0 : Fin 6),1})
    0 < δ ∧ (625/15552 : ℝ) ≤ 6-expectedValueAfter (law.transition (edgeSubsetFitness ends w 100)) C x := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 4)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable

  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 6 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,o]
  let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
  let δ := min (law.weight {(0 : Fin 6)}) (law.weight {(0 : Fin 6),1})
  have hδ : δ = (625/46656 : ℝ) := by
    norm_num [δ,law,independentBitLaw,mutationMaskWeight]
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have h := edgeSubset_connected_weight_drift_ge ends hends hnoloop x o hconn hO
    w hw 100 hp law (0 : Fin 6) 1 (by decide)
  change δ*(C x-C o) ≤ C x-expectedValueAfter (law.transition (edgeSubsetFitness ends w 100)) C x at h
  have hdiff : C x-C o = (3 : ℝ) := by rw [hcx,hco]; norm_num
  rw [hδ,hdiff] at h
  have hscale : (625/46656 : ℝ)*3 = 625/15552 := by norm_num
  rw [hscale,hcx] at h
  refine ⟨?_,h⟩
  change 0 < δ
  rw [hδ]
  norm_num

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let C := fun z : BitString 3 => ∑ i, if z i then (1 : ℝ) else 0
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      (∀ z, (edgeSubsetGraph ends z).Connected →
        (C z-C o ≤ 0 ↔ (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o)) ∧
      ∃ a : ℝ, 0 < a ∧
        (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C o = a) ∧
        ∀ z, (edgeSubsetGraph ends z).Connected → (C z-C o ≤ 0 ↔ C z-C o < a) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  obtain ⟨o,ho,hmin,hzero,hthreshold⟩ :=
    edgeSubset_exists_connected_optimum_target_gaps ends (fun _ => 1) (by intro i; norm_num) hconn
  refine ⟨o,ho,hmin,hzero,?_⟩
  rcases hthreshold 0 with hall | ⟨a,ha,hat,hsep⟩
  · exact False.elim (hcycle ((hzero x hconn).mp (hall x hconn)).1.isAcyclic)
  · exact ⟨a,ha,hat,hsep⟩




/-- info: @edgeSubset_exists_connected_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  0 < law.weight {i} →
                    0 < law.weight {i, j} →
                      (edgeSubsetGraph ends fun x => true).Connected →
                        have C := fun z => ∑ k, if z k = true then w k else 0;
                        have P := law.transition (edgeSubsetFitness ends w penalty);
                        have δ := min (law.weight {i}) (law.weight {i, j});
                        ∃ o,
                          (edgeSubsetGraph ends o).IsTree ∧
                            (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                              ((∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).Connected →
                                    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x = 0) ∨
                                ∃ a,
                                  0 < a ∧
                                    (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z - C o = a) ∧
                                      ∀ (x : BitString m),
                                        (edgeSubsetGraph ends x).Connected →
                                          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
                                            ENNReal.ofReal
                                              (if C x - C o ≤ 0 then 0 else δ⁻¹ * (1 + Real.log ((C x - C o) / a)))) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_connected_runtime_bound


/-- info: @edgeSubset_independent_exists_connected_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              2 ≤ m →
                ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
                  (edgeSubsetGraph ends fun x => true).Connected →
                    have C := fun z => ∑ k, if z k = true then w k else 0;
                    have law := independentBitLaw p ⋯ ⋯;
                    have P := law.transition (edgeSubsetFitness ends w penalty);
                    have δ := min (p * (1 - p) ^ (m - 1)) (p ^ 2 * (1 - p) ^ (m - 2));
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ((∀ (x : BitString m),
                              (edgeSubsetGraph ends x).Connected →
                                runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x = 0) ∨
                            ∃ a,
                              0 < a ∧
                                (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z - C o = a) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).Connected →
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
                                        ENNReal.ofReal
                                          (if C x - C o ≤ 0 then 0 else δ⁻¹ * (1 + Real.log ((C x - C o) / a)))) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_exists_connected_runtime_bound

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let x : BitString 3 := fun _ => true
    let w : Fin 3 → ℝ := fun _ => 1
    let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
    let law := independentBitLaw (n := 3) (1/3) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    ∃ opt : BitString 3, ∃ a : ℝ, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 2 ∧
      0 < a ∧ (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C opt = a) ∧
      1 ≤ runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ≤
        ENNReal.ofReal ((27/2 : ℝ)*(1+Real.log ((3-C opt)/a))) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  let w : Fin 3 → ℝ := fun _ => 1
  let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 < w k := by intro k; norm_num [w]
  have hcx : C x = 3 := by norm_num [C,w,x]
  let law := independentBitLaw (n := 3) (1/3) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let d := min (law.weight {(0 : Fin 3)}) (law.weight {(0 : Fin 3),1})
  have hcoef : d⁻¹ = (27/2 : ℝ) := by
    norm_num [d,law,independentBitLaw,mutationMaskWeight]
  have hp : (∑ k, w k) < (100 : ℝ) := by norm_num [w]
  have hmass (M : MutationMask 3) : 0 < law.weight M := by
    change 0 < (1/3 : ℝ)^M.card*(1-1/3)^(3-M.card)
    exact mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  obtain ⟨opt,hop,hmin,hcases⟩ :=
    edgeSubset_exists_connected_runtime_bound ends hends hnoloop w hw 100 hp
      law (0 : Fin 3) 1 (by decide) (hmass _) (hmass _) hconn
  have hu : C opt ≤ 2 := by
    obtain ⟨i,_,_,hy,hcost,_⟩ :=
      edgeSubset_cyclic_exists_accepted_singleton_deletion ends w hw 100 x hconn hcycle
    have h := hmin _ hy
    change C _ = C x-w i at hcost
    change C opt ≤ C _ at h
    rw [hcx,show w i = 1 from rfl] at hcost
    linarith only [h,hcost]
  let T : Set (BitString 3) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt}
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hn : x ∉ T := by
    intro h
    exact hactive (sub_nonpos.mpr h.2)
  have hN : finiteHorizonRuntime P T 1 x = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem P T 0 x hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup P T x := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup P T 1 x
    rw [hN] at h
    simpa using h
  rcases hcases with hall | ⟨a,ha,hatt,hupper⟩
  · have hz := hall x hconn
    change runtimeSup P T x = 0 at hz
    rw [hz] at hlo
    norm_num at hlo
  · have hb := hupper x hconn
    change runtimeSup P T x ≤ ENNReal.ofReal
      (if C x-C opt ≤ 0 then 0 else d⁻¹*(1+Real.log ((C x-C opt)/a))) at hb
    rw [if_neg hactive,hcoef,hcx] at hb
    exact ⟨opt,a,hop,hmin,hu,ha,hatt,hlo,hb⟩

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 4)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    ∃ opt : BitString 6, ∃ a : ℝ, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      0 < a ∧ (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C opt = a) ∧
      1 ≤ runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log ((6-C opt)/a))) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 4)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable

  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 6 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,o]
  let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let d : ℝ := min ((1/6)*(1-1/6)^(6-1)) ((1/6)^2*(1-1/6)^(6-2))
  have hcoef : d⁻¹ = (46656/625 : ℝ) := by norm_num [d]
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hconn.mono
    intro u v hab
    change (∃ k, x k = true ∧ s((ends k).1,(ends k).2) = s(u,v)) ∧ u ≠ v at hab
    obtain ⟨⟨k,_,he⟩,hne⟩ := hab
    exact ⟨⟨k,rfl,he⟩,hne⟩
  obtain ⟨opt,hop,hmin,hcases⟩ :=
    edgeSubset_independent_exists_connected_runtime_bound ends hends hnoloop w hw
      100 hp (by decide) (1/6) (by norm_num) (by norm_num) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  let T : Set (BitString 6) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt}
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hn : x ∉ T := by
    intro h
    exact hactive (sub_nonpos.mpr h.2)
  have hN : finiteHorizonRuntime P T 1 x = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem P T 0 x hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup P T x := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup P T 1 x
    rw [hN] at h
    simpa using h
  rcases hcases with hall | ⟨a,ha,hatt,hupper⟩
  · have hz := hall x hconn
    change runtimeSup P T x = 0 at hz
    rw [hz] at hlo
    norm_num at hlo
  · have hb := hupper x hconn
    change runtimeSup P T x ≤ ENNReal.ofReal
      (if C x-C opt ≤ 0 then 0 else d⁻¹*(1+Real.log ((C x-C opt)/a))) at hb
    rw [if_neg hactive,hcoef,hcx] at hb
    exact ⟨opt,a,hop,hmin,hu,ha,hatt,hlo,hb⟩




/-- info: @edgeSubset_queryTransition : {V : Type u_1} →
  {m : ℕ} →
    (Fin m → V × V) → (Fin m → ℝ) → ℝ → StaticUnaryUnbiasedMutation m → TransitionMatrix (BitString m × BitString m) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_queryTransition


/-- info: @edgeSubset_queryTransition_stochastic : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ) (penalty : ℝ)
  (law : StaticUnaryUnbiasedMutation m), IsStochastic (edgeSubset_queryTransition ends w penalty law) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_queryTransition_stochastic


/-- info: @edgeSubset_exists_optimum_query_clock : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 < w i) →
    ∀ (penalty : ℝ),
      ∑ i, w i < penalty →
        ∀ (law : StaticUnaryUnbiasedMutation m),
          (edgeSubsetGraph ends fun x => true).Connected →
            have C := fun z => ∑ i, if z i = true then w i else 0;
            ∃ o,
              (edgeSubsetGraph ends o).IsTree ∧
                (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                  ∀ (x : BitString m),
                    (edgeSubsetGraph ends x).Connected →
                      runtimeSup (edgeSubset_queryTransition ends w penalty law)
                            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o} (x, x) =
                          runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
                            {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ∧
                        ∫⁻ (path : ℕ → BitString m × BitString m),
                            transitionTrajectoryFirstHittingTime {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o}
                                (x, x) path +
                              1 ∂transitionTrajectoryMeasure (edgeSubset_queryTransition ends w penalty law) ⋯ (x, x) =
                          runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
                              {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x +
                            1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_optimum_query_clock


/-- info: @edgeSubset_independent_exists_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              2 ≤ m →
                ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
                  (edgeSubsetGraph ends fun x => true).Connected →
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    have law := independentBitLaw p ⋯ ⋯;
                    let J := edgeSubset_queryTransition ends w penalty law;
                    have δ := min (p * (1 - p) ^ (m - 1)) (p ^ 2 * (1 - p) ^ (m - 2));
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ((∀ (x : BitString m),
                              (edgeSubsetGraph ends x).Connected →
                                runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) = 0 ∧
                                  ∫⁻ (path : ℕ → BitString m × BitString m),
                                      transitionTrajectoryFirstHittingTime
                                          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) path +
                                        1 ∂transitionTrajectoryMeasure J ⋯ (x, x) =
                                    1) ∨
                            ∃ a,
                              0 < a ∧
                                (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z - C o = a) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).Connected →
                                      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) ≤
                                          ENNReal.ofReal
                                            (if C x - C o ≤ 0 then 0 else δ⁻¹ * (1 + Real.log ((C x - C o) / a))) ∧
                                        ∫⁻ (path : ℕ → BitString m × BitString m),
                                            transitionTrajectoryFirstHittingTime
                                                {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) path +
                                              1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                          ENNReal.ofReal
                                              (if C x - C o ≤ 0 then 0 else δ⁻¹ * (1 + Real.log ((C x - C o) / a))) +
                                            1) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_exists_query_runtime_bound

example {V : Type*} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
    (penalty : ℝ) (hm : 2 ≤ m) :
    edgeSubset_queryTransition ends w penalty (uniformTwoBitLaw hm) =
      edgeSubset_twoBit_queryTransition ends w penalty hm := rfl

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let x : BitString 3 := fun _ => true
    let w : Fin 3 → ℝ := fun _ => 1
    let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
    let law := independentBitLaw (n := 3) 0 (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o z : BitString 3) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (z,z) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (z,z)
    ∃ opt : BitString 3, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ E opt opt = 1 ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) =
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt} x ∧
      2 ≤ E opt x := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  let w : Fin 3 → ℝ := fun _ => 1
  let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
  let law := independentBitLaw (n := 3) 0 (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o z : BitString 3) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (z,z) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (z,z)
  have hw : ∀ k, 0 < w k := by intro k; norm_num [w]
  have hp : (∑ k, w k) < (100 : ℝ) := by norm_num [w]
  obtain ⟨opt,hop,hmin,hclock⟩ :=
    edgeSubset_exists_optimum_query_clock ends w hw 100 hp law hconn
  let T : Set (BitString 3) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt}
  have hN : ∀ N, finiteHorizonRuntime P T N opt = 0 := by
    intro N
    cases N with
    | zero => rfl
    | succ N => exact finiteHorizonRuntime_succ_of_mem P T N opt ⟨hop,le_refl _⟩
  have hrt : runtimeSup P T opt = 0 := by
    unfold runtimeSup
    simp only [hN,ENNReal.ofReal_zero,iSup_const]
  have hi := (hclock opt hop.connected).2
  change E opt opt = runtimeSup P T opt+1 at hi
  rw [hrt,zero_add] at hi
  have hn : x ∉ T := fun h => hcycle h.1.isAcyclic
  have hfirst : finiteHorizonRuntime P T 1 x = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem P T 0 x hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup P T x := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup P T 1 x
    rw [hfirst] at h
    simpa using h
  have hc := hclock x hconn
  have he : E opt x = runtimeSup P T x+1 := hc.2
  refine ⟨opt,hop,hmin,hi,hc.1,?_⟩
  change (2 : ENNReal) ≤ E opt x
  rw [he]
  calc
    (2 : ENNReal) = 1+1 := by norm_num
    _ ≤ runtimeSup P T x+1 := add_le_add hlo (le_refl (1 : ENNReal))

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 4)
    let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o z : BitString 6) =>
      ∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (z,z) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (z,z)
    ∃ opt : BitString 6, ∃ a : ℝ, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      0 < a ∧ (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C opt = a) ∧
      1 ≤ runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log ((6-C opt)/a))) ∧
      E opt x ≤ ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log ((6-C opt)/a)))+1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 4)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable

  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let w : Fin 6 → ℝ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hcx : C x = 6 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,x]
  have hco : C o = 3 := by
    simp only [C,Fin.sum_univ_succ]
    norm_num [w,o]
  let law := independentBitLaw (n := 6) (1/6) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  let d : ℝ := min ((1/6)*(1-1/6)^(6-1)) ((1/6)^2*(1-1/6)^(6-2))
  have hcoef : d⁻¹ = (46656/625 : ℝ) := by norm_num [d]
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hconn.mono
    intro u v hab
    change (∃ k, x k = true ∧ s((ends k).1,(ends k).2) = s(u,v)) ∧ u ≠ v at hab
    obtain ⟨⟨k,_,he⟩,hne⟩ := hab
    exact ⟨⟨k,rfl,he⟩,hne⟩
  let E := fun (o z : BitString 6) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (z,z) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (z,z)
  obtain ⟨opt,hop,hmin,hcases⟩ :=
    edgeSubset_independent_exists_query_runtime_bound ends hends hnoloop w hw
      100 hp (by decide) (1/6) (by norm_num) (by norm_num) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  let Q : Set (BitString 6 × BitString 6) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hn : (x,x) ∉ Q := fun h => hactive (sub_nonpos.mpr h.2)
  have hfirst : finiteHorizonRuntime J Q 1 (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q 0 (x,x) hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup J Q (x,x) := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
    rw [hfirst] at h
    simpa using h
  rcases hcases with hall | ⟨a,ha,hatt,hupper⟩
  · have hz := (hall x hconn).1
    change runtimeSup J Q (x,x) = 0 at hz
    rw [hz] at hlo
    norm_num at hlo
  · obtain ⟨hphase,heval⟩ := hupper x hconn
    change runtimeSup J Q (x,x) ≤ ENNReal.ofReal
      (if C x-C opt ≤ 0 then 0 else d⁻¹*(1+Real.log ((C x-C opt)/a))) at hphase
    change E opt x ≤ ENNReal.ofReal
      (if C x-C opt ≤ 0 then 0 else d⁻¹*(1+Real.log ((C x-C opt)/a)))+1 at heval
    rw [if_neg hactive,hcoef,hcx] at hphase heval
    exact ⟨opt,a,hop,hmin,hu,ha,hatt,hlo,hphase,heval⟩




/-- info: @edgeSubset_independent_integer_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have w := fun i => ↑(W i);
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  let p := 1 / ↑m;
                  have law := independentBitLaw p ⋯ ⋯;
                  let J := edgeSubset_queryTransition ends w penalty law;
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∃ wmax,
                          (∃ i, w i = wmax) ∧
                            (∀ (i : Fin m), w i ≤ wmax) ∧
                              have B := ↑(Nat.card V - 1) * wmax;
                              have R := fun x =>
                                if C x - C o ≤ 0 then 0 else ↑m ^ 2 / (1 - 1 / ↑m) ^ (m - 2) * (1 + Real.log B);
                              ∀ (x : BitString m),
                                (edgeSubsetGraph ends x).IsTree →
                                  runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) ≤
                                      ENNReal.ofReal (R x) ∧
                                    ∫⁻ (path : ℕ → BitString m × BitString m),
                                        transitionTrajectoryFirstHittingTime
                                            {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) path +
                                          1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                      ENNReal.ofReal (R x) + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_integer_query_runtime_bound

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let law := independentBitLaw (n := 6) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      1 ≤ runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log 6))+1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let law := independentBitLaw (n := 6) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  have hw : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ i, (W i : ℝ)) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [W]
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,o]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hO.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  let E := fun opt : BitString 6 =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_integer_query_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  obtain ⟨hphase,heval⟩ := hbounds x hx
  let r : ℝ := if C x-C opt ≤ 0 then 0 else
    (((6 : ℕ) : ℝ)^2/(1-1/((6 : ℕ) : ℝ))^(6-2))*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)))
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
    ENNReal.ofReal r at hphase
  change E opt ≤ ENNReal.ofReal r+1 at heval
  have hr : r = (46656/625 : ℝ)*(1+Real.log 6) := by
    dsimp only [r]
    rw [if_neg hactive,hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at hphase heval
  let Q : Set (BitString 6 × BitString 6) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hn : (x,x) ∉ Q := fun h => hactive (sub_nonpos.mpr h.2)
  have hfirst : finiteHorizonRuntime J Q 1 (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q 0 (x,x) hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup J Q (x,x) := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
    rw [hfirst] at h
    simpa using h
  exact ⟨opt,hop,hmin,hu,hlo,hphase,heval⟩




/-- info: @edgeSubset_independent_integer_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have w := fun i => ↑(W i);
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  let p := 1 / ↑m;
                  have law := independentBitLaw p ⋯ ⋯;
                  let J := edgeSubset_queryTransition ends w penalty law;
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∃ wmax,
                          (∃ i, w i = wmax) ∧
                            (∀ (i : Fin m), w i ≤ wmax) ∧
                              have K := ↑m ^ 2 / (1 - 1 / ↑m) ^ (m - 2) * (1 + Real.log (↑(Nat.card V - 1) * wmax));
                              ∀ (x : BitString m),
                                (edgeSubsetGraph ends x).IsTree →
                                  runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) ≤
                                      ENNReal.ofReal K ∧
                                    ∫⁻ (path : ℕ → BitString m × BitString m),
                                        transitionTrajectoryFirstHittingTime
                                            {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) path +
                                          1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                      ENNReal.ofReal K -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_integer_physical_runtime_bound

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let law := independentBitLaw (n := 6) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      1 ≤ runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (opt,opt) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (opt,opt)) ≤
        ENNReal.ofReal ((46656/625 : ℝ)*(1+Real.log 6)) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let law := independentBitLaw (n := 6) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  have hw : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ i, (W i : ℝ)) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [W]
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,o]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hO.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  let E := fun (opt start : BitString 6) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_integer_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  obtain ⟨hphase,heval⟩ := hbounds x hx
  let r : ℝ :=
    (((6 : ℕ) : ℝ)^2/(1-1/((6 : ℕ) : ℝ))^(6-2))*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)))
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
    ENNReal.ofReal r at hphase
  change E opt x ≤ ENNReal.ofReal r at heval
  obtain ⟨_hoptindex,hinit⟩ := hbounds opt hop
  change E opt opt ≤ ENNReal.ofReal r at hinit
  have hr : r = (46656/625 : ℝ)*(1+Real.log 6) := by
    dsimp only [r]
    rw [hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at hphase heval hinit
  let Q : Set (BitString 6 × BitString 6) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hn : (x,x) ∉ Q := fun h => hactive (sub_nonpos.mpr h.2)
  have hfirst : finiteHorizonRuntime J Q 1 (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q 0 (x,x) hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup J Q (x,x) := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
    rw [hfirst] at h
    simpa using h
  exact ⟨opt,hop,hmin,hu,hlo,hphase,heval,hinit⟩




/-- info: @zeroToTwoBitLaw : {m : ℕ} → 2 ≤ m → (p : ℝ) → 0 ≤ p → p ≤ 1 → StaticUnaryUnbiasedMutation m -/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw


/-- info: @zeroToTwoBitLaw_mask_probabilities : ∀ {m : ℕ} (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
  (∀ (M : MutationMask m),
      (zeroToTwoBitLaw hm p hp0 hp1).weight M =
        (if Finset.card M = 0 then 0 else p ^ Finset.card M * (1 - p) ^ (m - Finset.card M)) +
          if Finset.card M = 2 then (1 - p) ^ m * (2 / (↑m * (↑m - 1))) else 0) ∧
    (0 < p → p < 1 → ∀ (M : MutationMask m), Finset.Nonempty M → 0 < (zeroToTwoBitLaw hm p hp0 hp1).weight M) -/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities


/-- info: @edgeSubset_selected_tree_of_small_dimension : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              m ≤ 3 →
                ∀ (x : BitString m),
                  (edgeSubsetGraph ends x).IsTree →
                    ∀ (M : MutationMask m),
                      (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)).IsTree -/
#guard_msgs in
#check @ECRuntime.edgeSubset_selected_tree_of_small_dimension

example :
    let L := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
    L.weight ∅ = 0 ∧ L.weight {0} = 4/27 ∧ L.weight {0,1} = 14/81 ∧
      L.weight Finset.univ = 1/27 ∧ L.weight {0} < L.weight {0,1} ∧
      ∀ M : MutationMask 3, M.Nonempty → 0 < L.weight M := by
  have h := zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
    (by norm_num) (by norm_num)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,h.2 (by norm_num) (by norm_num)⟩
  all_goals norm_num [h.1]

example :
    let L0 := zeroToTwoBitLaw (m := 3) (by decide) (0 : ℝ) (by norm_num) (by norm_num)
    let L1 := zeroToTwoBitLaw (m := 3) (by decide) (1 : ℝ) (by norm_num) (by norm_num)
    L0.weight ∅ = 0 ∧ L0.weight {0,1} = 1/3 ∧ L0.weight Finset.univ = 0 ∧
      L1.weight {0} = 0 ∧ L1.weight Finset.univ = 1 := by
  have h0 := (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (0 : ℝ)
    (by norm_num) (by norm_num)).1
  have h1 := (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1 : ℝ)
    (by norm_num) (by norm_num)).1
  dsimp only
  norm_num [h0,h1]

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
    let x : BitString 3 := fun k => decide (k.val < 2)
    let w : Fin 3 → ℝ := fun k => if k.val = 1 then 2 else 1
    let fit := edgeSubsetFitness ends w 100
    let L := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
    (∀ M : MutationMask 3, (edgeSubsetGraph ends (selectedAfterMask fit x M)).IsTree) ∧
      selectedAfterMask fit x {2} = x ∧
      ¬ (edgeSubsetGraph ends (mutateWithMask x {2})).IsAcyclic ∧
      0 < L.weight Finset.univ := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
  let x : BitString 3 := fun k => decide (k.val < 2)
  let w : Fin 3 → ℝ := fun k => if k.val = 1 then 2 else 1
  let fit := edgeSubsetFitness ends w 100
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have htree (M : MutationMask 3) : (edgeSubsetGraph ends (selectedAfterMask fit x M)).IsTree :=
    edgeSubset_selected_tree_of_small_dimension ends hends hnoloop w hw 100 hp (by decide) x hx M
  have hraw : mutateWithMask x {2} = allOnes 3 := by
    funext k
    fin_cases k <;> norm_num [mutateWithMask,x,allOnes] <;> decide
  have htop : edgeSubsetGraph ends (allOnes 3) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,allOnes,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hcycle : ¬ (edgeSubsetGraph ends (mutateWithMask x {2})).IsAcyclic := by
    rw [hraw,htop,← SimpleGraph.cycleGraph_three_eq_top]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have hrejected : selectedAfterMask fit x {2} = x := by
    by_cases ha : Accepts fit x (mutateWithMask x {2})
    · have hs : selectedAfterMask fit x {2} = mutateWithMask x {2} :=
        elitistSelect_of_accepts _ _ _ ha
      have ht := htree {2}
      rw [hs] at ht
      exact False.elim (hcycle ht.isAcyclic)
    · exact elitistSelect_of_rejects _ _ _ ha
  refine ⟨htree,hrejected,hcycle,?_⟩
  exact (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
    (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num) Finset.univ
      ⟨0,Finset.mem_univ _⟩




/-- info: @edgeSubset_tree_weight_drift_ge : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (t o : BitString m),
        (edgeSubsetGraph ends t).IsTree →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 ≤ w i) →
                ∀ (penalty : ℝ),
                  ∑ i, w i < penalty →
                    ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                      i ≠ j →
                        have C := fun z => ∑ k, if z k = true then w k else 0;
                        law.weight {i, j} * (C t - C o) ≤
                          C t - expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C t -/
#guard_msgs in
#check @ECRuntime.edgeSubset_tree_weight_drift_ge


/-- info: @zeroToTwoBitLaw_standard_pair_min : ∀ {m : ℕ} (hm : 4 ≤ m) (i j : Fin m),
  i ≠ j →
    let p := 1 / ↑m;
    have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
    law.weight {i} = (1 - p) ^ (m - 2) * ((↑m - 1) / ↑m ^ 2) ∧
      law.weight {i, j} = (1 - p) ^ (m - 2) * ((3 * ↑m - 2) / ↑m ^ 3) ∧
        min (law.weight {i}) (law.weight {i, j}) = law.weight {i, j} -/
#guard_msgs in
#check @ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
    let x : BitString 3 := fun k => decide (k.val < 2)
    let o : BitString 3 := fun k => decide (k.val ≠ 1)
    let w : Fin 3 → ℝ := fun k => if k.val = 1 then 2 else 1
    let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
    let fit := edgeSubsetFitness ends w 100
    let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
    C x = 3 ∧ C o = 2 ∧ law.weight {0,1} = 14/81 ∧
      law.weight {0} < law.weight {0,1} ∧
      (14/81 : ℝ) ≤ C x-expectedValueAfter (law.transition fit) C x ∧
      0 < law.weight Finset.univ := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
  let x : BitString 3 := fun k => decide (k.val < 2)
  let w : Fin 3 → ℝ := fun k => if k.val = 1 then 2 else 1
  let fit := edgeSubsetFitness ends w 100
  let o : BitString 3 := fun k => decide (k.val ≠ 1)
  let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
  let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hw : ∀ k, 0 < w k := by
    intro k
    dsimp only [w]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w]
  have ho : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]
        decide).reachable
  have hcx : C x = 3 := by norm_num [C,w,x,Fin.sum_univ_succ]
  have hco : C o = 2 := by norm_num [C,w,o,Fin.sum_univ_succ]
  have hweights := (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
    (by norm_num) (by norm_num)).1
  have hmass : law.weight {0,1} = 14/81 := by norm_num [law,hweights]
  have hcompare : law.weight {0} < law.weight {0,1} := by norm_num [law,hweights]
  have hstrict : 0 < law.weight Finset.univ :=
    (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
      (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num) Finset.univ
        ⟨0,Finset.mem_univ _⟩
  refine ⟨hcx,hco,hmass,hcompare,?_,hstrict⟩
  have hd := edgeSubset_tree_weight_drift_ge ends hends hnoloop x o hx ho w
    (fun k => (hw k).le) 100 hp law 0 1 (by decide)
  change law.weight {0,1}*(C x-C o) ≤ C x-expectedValueAfter (law.transition fit) C x at hd
  have hgap : law.weight {0,1}*(C x-C o) = (14/81 : ℝ) := by
    rw [hmass,hcx,hco]
    norm_num
  rw [hgap] at hd
  exact hd

example :
    let law := zeroToTwoBitLaw (m := 4) (by decide) (1/((4 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    law.weight {0} = 27/256 ∧ law.weight {0,1} = 45/512 ∧
      min (law.weight {0}) (law.weight {0,1}) = 45/512 ∧
      (law.weight {0,1})⁻¹ = 512/45 := by
  have h := zeroToTwoBitLaw_standard_pair_min (m := 4) (by decide) 0 1 (by decide)
  have hs := h.1
  have hq := h.2.1
  have hm := h.2.2
  norm_num at hs hq
  dsimp only
  refine ⟨hs,hq,hm.trans hq,?_⟩
  have hi := congrArg (fun r : ℝ => r⁻¹) hq
  norm_num at hi
  exact hi




/-- info: @edgeSubset_zeroToTwo_integer_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have w := fun i => ↑(W i);
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  let p := 1 / ↑m;
                  have law := zeroToTwoBitLaw hm p ⋯ ⋯;
                  have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                  let J := edgeSubset_queryTransition ends w penalty law;
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∃ wmax,
                          (∃ i, w i = wmax) ∧
                            (∀ (i : Fin m), w i ≤ wmax) ∧
                              have K := q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax));
                              ∀ (x : BitString m),
                                (edgeSubsetGraph ends x).IsTree →
                                  runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) ≤
                                      ENNReal.ofReal K ∧
                                    ∫⁻ (path : ℕ → BitString m × BitString m),
                                        transitionTrajectoryFirstHittingTime
                                            {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x, x) path +
                                          1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                      ENNReal.ofReal K -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_integer_physical_runtime_bound

example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val < 3)
    let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let law := zeroToTwoBitLaw (m := 6) (by decide) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    ∃ opt : BitString 6, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 3 ∧
      1 ≤ runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
        ENNReal.ofReal ((17496/625 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)) ≤
        ENNReal.ofReal ((17496/625 : ℝ)*(1+Real.log 6)) ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (opt,opt) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (opt,opt)) ≤
        ENNReal.ofReal ((17496/625 : ℝ)*(1+Real.log 6)) := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 :=
    ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val < 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends x).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends x).Adj 0 3 by
        norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]; decide).reachable
  have hfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  let o : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 3 ∨ k.val = 5)
  have hO : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨2,?_⟩
    intro v
    fin_cases v
    · exact (show (edgeSubsetGraph ends o).Adj 2 0 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 2 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 2 3 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]; decide).reachable
  let W : Fin 6 → ℤ := fun k => if k.val = 0 ∨ k.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let law := zeroToTwoBitLaw (m := 6) (by decide) (1/((6 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  have hw : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ i, (W i : ℝ)) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [W]
  have hcx : C x = 5 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 5
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,x]
  have hco : C o = 3 := by
    change (∑ k : Fin 6, if o k then w k else 0) = 3
    simp only [Fin.sum_univ_succ]
    norm_num [w,W,o]
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hO.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  let E := fun (opt start : BitString 6) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_integer_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient
  have hu : C opt ≤ 3 := by
    have h := hmin o hO
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hactive : ¬ C x-C opt ≤ (0 : ℝ) := by
    rw [hcx]
    linarith only [hu]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  obtain ⟨hphase,heval⟩ := hbounds x hx
  let p6 : ℝ := 1/((6 : ℕ) : ℝ)
  let q6 : ℝ := p6^2*(1-p6)^(6-2)+(1-p6)^6*(2/(((6 : ℕ) : ℝ)*(((6 : ℕ) : ℝ)-1)))
  let r : ℝ := q6⁻¹*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)))
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ≤
    ENNReal.ofReal r at hphase
  change E opt x ≤ ENNReal.ofReal r at heval
  obtain ⟨_hoptindex,hinit⟩ := hbounds opt hop
  change E opt opt ≤ ENNReal.ofReal r at hinit
  have hr : r = (17496/625 : ℝ)*(1+Real.log 6) := by
    dsimp only [r,q6,p6]
    rw [hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at hphase heval hinit
  let Q : Set (BitString 6 × BitString 6) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hn : (x,x) ∉ Q := fun h => hactive (sub_nonpos.mpr h.2)
  have hfirst : finiteHorizonRuntime J Q 1 (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q 0 (x,x) hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup J Q (x,x) := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
    rw [hfirst] at h
    simpa using h
  exact ⟨opt,hop,hmin,hu,hlo,hphase,heval,hinit⟩

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
    let x : BitString 3 := fun k => decide (k.val < 2)
    let W : Fin 3 → ℤ := fun k => if k.val = 1 then 2 else 1
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
    let law := zeroToTwoBitLaw (m := 3) (by decide) (1/((3 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    ∃ opt : BitString 3, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧ C opt ≤ 2 ∧
      1 ≤ runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) ∧
      (∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)) ≤
        ENNReal.ofReal ((81/14 : ℝ)*(1+Real.log 4)) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]
  let x : BitString 3 := fun k => decide (k.val < 2)
  let W : Fin 3 → ℤ := fun k => if k.val = 1 then 2 else 1
  let w := fun k => (W k : ℝ)
  let fit := edgeSubsetFitness ends w 100
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hW : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hw : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hW k
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w,W]
  let o : BitString 3 := fun k => decide (k.val ≠ 1)
  let C := fun z : BitString 3 => ∑ k, if z k then w k else 0
  let law := zeroToTwoBitLaw (m := 3) (by decide) (1/((3 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  have ho : (edgeSubsetGraph ends o).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show (edgeSubsetGraph ends o).Adj 0 1 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]).reachable
    · exact (show (edgeSubsetGraph ends o).Adj 0 2 by
        norm_num [edgeSubsetGraph,ends,o,Fin.exists_fin_succ]
        decide).reachable
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hconn.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  have hcx : C x = 3 := by norm_num [C,w,W,x,Fin.sum_univ_succ]
  have hco : C o = 2 := by norm_num [C,w,W,o,Fin.sum_univ_succ]
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_integer_physical_runtime_bound ends hends hnoloop W hW
      100 hp (by decide) hambient
  have hu : C opt ≤ 2 := by
    have h := hmin o ho
    change C opt ≤ C o at h
    rw [hco] at h
    exact h
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (1 : Fin 3)
      norm_num [w,W] at h
      exact h
  obtain ⟨_hphase,heval⟩ := hbounds x hx
  let p3 : ℝ := 1/((3 : ℕ) : ℝ)
  let q3 : ℝ := p3^2*(1-p3)^(3-2)+(1-p3)^3*(2/(((3 : ℕ) : ℝ)*(((3 : ℕ) : ℝ)-1)))
  let r : ℝ := q3⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)))
  change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
    transitionTrajectoryFirstHittingTime
      {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (x,x)) ≤
    ENNReal.ofReal r at heval
  have hr : r = (81/14 : ℝ)*(1+Real.log 4) := by
    dsimp only [r,q3,p3]
    rw [hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at heval
  let Q : Set (BitString 3 × BitString 3) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hn : (x,x) ∉ Q := by
    intro h
    have hcost : C x ≤ C opt := h.2
    rw [hcx] at hcost
    linarith only [hu,hcost]
  have hfirst : finiteHorizonRuntime J Q 1 (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q 0 (x,x) hn]
    simp [expectedValueAfter]
  have hlo : (1 : ENNReal) ≤ runtimeSup J Q (x,x) := by
    have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
    rw [hfirst] at h
    simpa using h
  exact ⟨opt,hop,hmin,hu,hlo,heval⟩

example :
    let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
    let x : BitString 2 := fun _ => true
    let W : Fin 2 → ℤ := fun k => if k.val = 1 then 2 else 1
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString 2 => ∑ k, if z k then w k else 0
    let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (opt start : BitString 2) =>
      ∫⁻ path : ℕ → (BitString 2 × BitString 2),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    ∃ opt : BitString 2, (edgeSubsetGraph ends opt).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C opt ≤ C z) ∧
      E opt x ≤ ENNReal.ofReal ((2 : ℝ)*(1+Real.log 4)) ∧ E opt opt = 1 := by
  classical
  let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
  let x : BitString 2 := fun _ => true
  let W : Fin 2 → ℤ := fun k => if k.val = 1 then 2 else 1
  let w := fun k => (W k : ℝ)
  let fit := edgeSubsetFitness ends w 100
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hW : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hw : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hW k
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w,W]
  let C := fun z : BitString 2 => ∑ k, if z k then w k else 0
  let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (opt start : BitString 2) =>
    ∫⁻ path : ℕ → (BitString 2 × BitString 2),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hconn
  obtain ⟨opt,hop,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_integer_physical_runtime_bound ends hends hnoloop W hW
      100 hp (by decide) hambient
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (1 : Fin 2)
      norm_num [w,W] at h
      exact h
  obtain ⟨_hphase,heval⟩ := hbounds x hx
  let p2 : ℝ := 1/((2 : ℕ) : ℝ)
  let q2 : ℝ := p2^2*(1-p2)^(2-2)+(1-p2)^2*(2/(((2 : ℕ) : ℝ)*(((2 : ℕ) : ℝ)-1)))
  let r : ℝ := q2⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)))
  change E opt x ≤ ENNReal.ofReal r at heval
  have hr : r = (2 : ℝ)*(1+Real.log 4) := by
    dsimp only [r,q2,p2]
    rw [hwm,Nat.card_eq_fintype_card]
    norm_num
  rw [hr] at heval
  refine ⟨opt,hop,hmin,heval,?_⟩
  let Q : Set (BitString 2 × BitString 2) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt}
  have hmem : (opt,opt) ∈ Q := ⟨hop,le_rfl⟩
  have hzero (path : ℕ → (BitString 2 × BitString 2)) :
      transitionTrajectoryFirstHittingTime Q (opt,opt) path = 0 := by
    have he : ∃ k, transitionTrajectoryState (opt,opt) path k ∈ Q := ⟨0,hmem⟩
    rw [transitionTrajectoryFirstHittingTime,dif_pos he]
    have hf : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he hmem)
    rw [hf]
    norm_num
  change (∫⁻ path : ℕ → (BitString 2 × BitString 2),
    transitionTrajectoryFirstHittingTime Q (opt,opt) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (opt,opt)) = 1
  simp_rw [hzero,zero_add]
  simp




/-- info: @edgeSubset_query_runtime_le_selected : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ) (penalty : ℝ)
  (law : StaticUnaryUnbiasedMutation m) (S : Set (BitString m)) [inst : DecidablePred fun z => z ∈ S] (x : BitString m),
  have P := law.transition (edgeSubsetFitness ends w penalty);
  let J := edgeSubset_queryTransition ends w penalty law;
  runtimeSup J {a | a.2 ∈ S} (x, x) ≤ runtimeSup P S x ∧
    ∫⁻ (path : ℕ → BitString m × BitString m),
        transitionTrajectoryFirstHittingTime {a | a.2 ∈ S} (x, x) path + 1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
      runtimeSup P S x + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_query_runtime_le_selected


/-- info: @edgeSubset_cyclic_integer_weight_drift_ge_singleton : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (W : Fin m → ℤ),
  (∀ (i : Fin m), 0 < W i) →
    ∀ (penalty : ℝ),
      ∑ i, ↑(W i) < penalty →
        ∀ (law : StaticUnaryUnbiasedMutation m) (i : Fin m) (x : BitString m),
          (edgeSubsetGraph ends x).Connected →
            ¬(edgeSubsetGraph ends x).IsAcyclic →
              have w := fun k => ↑(W k);
              have C := fun z => ∑ k, if z k = true then w k else 0;
              law.weight {i} ≤ C x - expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_singleton

example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let C := fun z : BitString 3 => ∑ i, if z i then (1 : ℝ) else 0
    let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
    (4 : ℝ)/27 ≤ C (fun _ => true)-
      expectedValueAfter (law.transition (edgeSubsetFitness ends (fun _ => 1) 100)) C (fun _ => true) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  let W : Fin 3 → ℤ := fun _ => 1
  let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have h := edgeSubset_cyclic_integer_weight_drift_ge_singleton ends W
    (by intro i; norm_num [W]) 100 (by norm_num [W,Fin.sum_univ_succ]) law 0 x hconn hcycle
  have hmass : law.weight {0} = (4 : ℝ)/27 := by
    have hweights := (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
      (by norm_num) (by norm_num)).1
    norm_num [law,hweights]
  rw [hmass] at h
  change (4 : ℝ)/27 ≤ (∑ k, if x k then (1 : ℝ) else 0)-
    expectedValueAfter (law.transition (edgeSubsetFitness ends (fun _ => 1) 100))
      (fun z => ∑ k, if z k then (1 : ℝ) else 0) x
  simpa only [W,Int.cast_one] using h

-- Initialization is evaluated even when the target is already attained.
example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let w : Fin 1 → ℝ := fun _ => 1
    let x : BitString 1 := fun _ => true
    let law := independentBitLaw (n := 1) (0 : ℝ) (by norm_num) (by norm_num)
    let J := edgeSubset_queryTransition ends w 2 law
    ∫⁻ path : ℕ → (BitString 1 × BitString 1),
      transitionTrajectoryFirstHittingTime {a | a.2 = x} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 2 law) (x,x) = 1 := by
  classical
  let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
  let w : Fin 1 → ℝ := fun _ => 1
  let x : BitString 1 := fun _ => true
  let law := independentBitLaw (n := 1) (0 : ℝ) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 2 law
  let Q : Set (BitString 1 × BitString 1) := {a | a.2 = x}
  have hzero (path : ℕ → (BitString 1 × BitString 1)) :
      transitionTrajectoryFirstHittingTime Q (x,x) path = 0 := by
    have he : ∃ k, transitionTrajectoryState (x,x) path k ∈ Q := ⟨0,rfl⟩
    rw [transitionTrajectoryFirstHittingTime,dif_pos he]
    have hf : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he rfl)
    rw [hf]
    norm_num
  change (∫⁻ path : ℕ → (BitString 1 × BitString 1),
    transitionTrajectoryFirstHittingTime Q (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 2 law) (x,x)) = 1
  simp_rw [hzero,zero_add]
  simp

-- Generic ANY-target clock fixture;negative weights deliberately test its full
-- scope. This is not a positive-weight source MST runtime counterexample.
example :
    let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
    let w : Fin 1 → ℝ := fun _ => -1
    let x : BitString 1 := fun _ => true
    let y : BitString 1 := fun _ => false
    let law := independentBitLaw (n := 1) (1 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 0)
    let J := edgeSubset_queryTransition ends w 0 law
    let S : Set (BitString 1) := {z | z = y}
    let Q : Set (BitString 1 × BitString 1) := {a | a.2 ∈ S}
    let E := ∫⁻ path : ℕ → (BitString 1 × BitString 1),
      transitionTrajectoryFirstHittingTime Q (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 0 law) (x,x)
    runtimeSup J Q (x,x) = 1 ∧ runtimeSup P S x = ⊤ ∧ E = 2 ∧
      runtimeSup J Q (x,x) ≤ runtimeSup P S x ∧ E ≤ runtimeSup P S x+1 := by
  classical
  let ends : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
  let w : Fin 1 → ℝ := fun _ => -1
  let x : BitString 1 := fun _ => true
  let y : BitString 1 := fun _ => false
  let law := independentBitLaw (n := 1) (1 : ℝ) (by norm_num) (by norm_num)
  let fit := edgeSubsetFitness ends w 0
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w 0 law
  let S : Set (BitString 1) := {z | z = y}
  let Q : Set (BitString 1 × BitString 1) := {a | a.2 ∈ S}
  let E := ∫⁻ path : ℕ → (BitString 1 × BitString 1),
    transitionTrajectoryFirstHittingTime Q (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 0 law) (x,x)
  have hcases (M : MutationMask 1) : M = ∅ ∨ M = {0} := by
    apply Finset.subset_singleton_iff.mp
    intro k _
    simp only [Finset.mem_singleton]
    apply Fin.ext
    omega
  have hweight (M : MutationMask 1) : law.weight M = if M = {0} then 1 else 0 := by
    rcases hcases M with rfl | rfl <;>
      norm_num [law,independentBitLaw,mutationMaskWeight]
  have hmut : mutateWithMask x ({0} : MutationMask 1) = y := by
    funext k
    have hk : k = (0 : Fin 1) := by apply Fin.ext; omega
    subst k
    simp [mutateWithMask,x,y]
  have hreject : ¬ Accepts fit x y := by
    norm_num [Accepts,fit,edgeSubsetFitness,w,x,y,Fin.sum_univ_one]
  have hselected (M : MutationMask 1) : selectedAfterMask fit x M = x := by
    rcases hcases M with rfl | rfl
    · simp [selectedAfterMask,elitistSelect]
    · change elitistSelect fit x (mutateWithMask x ({0} : MutationMask 1)) = x
      rw [hmut]
      exact elitistSelect_of_rejects fit x y hreject
  have hPexp (F : BitString 1 → ℝ) : expectedValueAfter P F x = F x := by
    change (∑ z, pushforwardWeight law.weight (selectedAfterMask fit x) z*F z) = F x
    rw [pushforwardWeight_expectation]
    simp_rw [hselected]
    rw [← Finset.sum_mul,law.weight_sum,one_mul]
  have hJexp (F : (BitString 1 × BitString 1) → ℝ) :
      expectedValueAfter J F (x,x) = F (x,y) := by
    change (∑ b, pushforwardWeight law.weight
      (fun M => (selectedAfterMask fit x M,mutateWithMask x M)) b*F b) = F (x,y)
    rw [pushforwardWeight_expectation]
    simp only [hweight,ite_mul,one_mul,zero_mul]
    simp [hselected,hmut]
  have hbad : x ∉ S := by
    intro h
    have hv := congrFun (show x = y from h) (0 : Fin 1)
    norm_num [x,y] at hv
  have hPN : ∀ N, finiteHorizonRuntime P S N x = (N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [finiteHorizonRuntime_succ_of_not_mem P S N x hbad,hPexp,ih]
      push_cast
      ring
  have hhit : ∀ N, finiteHorizonRuntime J Q N (x,y) = 0 := by
    intro N
    cases N with
    | zero => rfl
    | succ N => exact finiteHorizonRuntime_succ_of_mem J Q N (x,y) rfl
  have hJN (N : ℕ) : finiteHorizonRuntime J Q (N+1) (x,x) = 1 := by
    rw [finiteHorizonRuntime_succ_of_not_mem J Q N (x,x) hbad,hJexp,hhit]
    norm_num
  have hraw : runtimeSup J Q (x,x) = 1 := by
    apply le_antisymm
    · unfold runtimeSup
      apply iSup_le
      intro N
      cases N with
      | zero => simp
      | succ N => rw [hJN]; norm_num
    · have h := finiteHorizonRuntime_ofReal_le_runtimeSup J Q 1 (x,x)
      rw [hJN 0] at h
      simpa using h
  have htop : runtimeSup P S x = ⊤ := by
    simp only [runtimeSup,hPN,ENNReal.ofReal_natCast]
    exact ENNReal.iSup_natCast
  have he : E = 2 := by
    dsimp only [E]
    rw [MeasureTheory.lintegral_add_right _ measurable_const]
    rw [transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup,hraw]
    norm_num
  have hclock := edgeSubset_query_runtime_le_selected ends w 0 law S x
  change runtimeSup J Q (x,x) ≤ runtimeSup P S x ∧ E ≤ runtimeSup P S x+1 at hclock
  exact ⟨hraw,htop,he,hclock.1,hclock.2⟩




/-- info: edgeSubset_thresholdPotential_scalar : ∀ (s : ℝ),
  0 < s →
    have f := fun g => if g ≤ s then g / s else 1 + Real.log (g / s);
    (∀ (g : ℝ), 0 ≤ g → 0 ≤ f g) ∧
      MonotoneOn f (Set.Ici 0) ∧ ∀ (g b : ℝ), s ≤ g → 0 ≤ b → b ≤ g → g - b ≤ g * (f g - f b) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_thresholdPotential_scalar

-- Exercise both high-decrement branches,boundaries,and zero successor.
example :
    let f := fun g : ℝ => if g ≤ 2 then g/2 else 1+Real.log (g/2)
    f 0 = 0 ∧ f 2 = 1 ∧ 0 ≤ f 3 ∧ f 1 ≤ f 4 ∧
      (4 : ℝ)-3 ≤ 4*(f 4-f 3) ∧ (4 : ℝ)-1 ≤ 4*(f 4-f 1) ∧
      (2 : ℝ)-0 ≤ 2*(f 2-f 0) ∧ (4 : ℝ)-0 ≤ 4*(f 4-f 0) := by
  have h := edgeSubset_thresholdPotential_scalar 2 (by norm_num)
  refine ⟨?_,?_,h.1 3 (by norm_num),h.2.1 (by norm_num) (by norm_num) (by norm_num),
    h.2.2 4 3 (by norm_num) (by norm_num) (by norm_num),
    h.2.2 4 1 (by norm_num) (by norm_num) (by norm_num),
    h.2.2 2 0 (by norm_num) (by norm_num) (by norm_num),
    h.2.2 4 0 (by norm_num) (by norm_num) (by norm_num)⟩ <;> norm_num

-- The scalar certificate applies to positive REAL thresholds,not just integers.
example :
    let f := fun g : ℝ => if g ≤ 1/2 then g/(1/2) else 1+Real.log (g/(1/2))
    f (1/2) = 1 ∧ 0 ≤ f (1/4) ∧ f (1/4) ≤ f (3/4) ∧
      (3/4 : ℝ)-1/4 ≤ (3/4)*(f (3/4)-f (1/4)) := by
  have h := edgeSubset_thresholdPotential_scalar (1/2) (by norm_num)
  refine ⟨?_,h.1 (1/4) (by norm_num),
    h.2.1 (by norm_num) (by norm_num) (by norm_num),
    h.2.2 (3/4) (1/4) (by norm_num) (by norm_num) (by norm_num)⟩
  norm_num




/-- info: @edgeSubset_exists_integer_threshold_potential_drift : ∀ {V : Type u_1} [inst : Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  (edgeSubsetGraph ends fun x => true).Connected →
                    ∀ (k : ℕ),
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      have δ := min (law.weight {i}) (law.weight {i, j});
                      have s := ↑k + 1;
                      have f := fun g => if g ≤ s then g / s else 1 + Real.log (g / s);
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            let T := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k};
                            have F := fun z => if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then f (C z - C o) else 0;
                            (∀ (z : BitString m), 0 ≤ F z) ∧
                              (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → (F z = 0 ↔ z ∈ T)) ∧
                                ∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).Connected →
                                    x ∉ T → min δ (law.weight {i} / s) ≤ F x - expectedValueAfter P F x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_integer_threshold_potential_drift

-- Active high-gap TREE:actual source state,not an assumed drift witness.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let f := fun g : ℝ => if g ≤ 2 then g/2 else 1+Real.log (g/2)
    let F := fun (o z : BitString 3) =>
      if (edgeSubsetGraph ends z).Connected ∧
        ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1) then f (C z-C o) else 0
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
      (edgeSubsetGraph ends x).IsTree ∧ 4 ≤ C x-C o ∧
      F o o = 0 ∧ 0 < F o x ∧ (2 : ℝ)/27 ≤ F o x-expectedValueAfter P (F o) x := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let f := fun g : ℝ => if g ≤ 2 then g/2 else 1+Real.log (g/2)
  let F := fun (o z : BitString 3) =>
    if (edgeSubsetGraph ends z).Connected ∧
      ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1) then f (C z-C o) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,hnonneg,hzero,hdrift⟩ :=
    edgeSubset_exists_integer_threshold_potential_drift ends hends hnoloop W hw
      100 hp law 0 1 (by decide) hambient 1
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hnonneg hzero hdrift
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hbad : ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+1) := by
    intro h
    linarith only [h.2,hgap]
  have hop : F o o = 0 := by
    exact (hzero o ho.connected).mpr ⟨ho,by linarith⟩
  have hpos : 0 < F o x := by
    have hn : 0 ≤ F o x := hnonneg x
    have hne : F o x ≠ 0 := by intro he; exact hbad ((hzero x hconnx).mp he)
    exact lt_of_le_of_ne hn (Ne.symm hne)
  have hd := hdrift x hconnx hbad
  have hs : law.weight {0} = (4 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have ht : law.weight {0,1} = (2 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  change min (min (law.weight {0}) (law.weight {0,1})) (law.weight {0}/2) ≤
    F o x-expectedValueAfter P (F o) x at hd
  rw [hs,ht] at hd
  norm_num at hd
  exact ⟨o,ho,hco,htree,hgap,hop,hpos,hd⟩

-- A genuine cyclic state below the threshold;eta is STRICTLY below delta.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun _ => 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun _ => true
    let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let δ := min (law.weight {0}) (law.weight {0,1})
    let s : ℝ := 4
    let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
    let η := min δ (law.weight {0}/s)
    let F := fun (o z : BitString 3) =>
      if (edgeSubsetGraph ends z).Connected ∧
        ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(3 : ℝ))
      then f (C z-C o) else 0
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      0 ≤ C o ∧ C x-C o < 4 ∧ ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) ∧ η = (1 : ℝ)/27 ∧ η < δ ∧ F o o = 0 ∧
        (1 : ℝ)/27 ≤ F o x-expectedValueAfter P (F o) x := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun _ => 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun _ => true
  let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let δ := min (law.weight {0}) (law.weight {0,1})
  let s : ℝ := 4
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  let η := min δ (law.weight {0}/s)
  let F := fun (o z : BitString 3) =>
    if (edgeSubsetGraph ends z).Connected ∧
      ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(3 : ℝ))
    then f (C z-C o) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hconn
  obtain ⟨o,ho,hopt,hcert⟩ := edgeSubset_exists_integer_threshold_potential_drift
    ends hends hnoloop W (by intro i; norm_num [W])
    100 (by norm_num [W,Fin.sum_univ_succ]) law 0 1 (by decide) hambient 3
  obtain ⟨_hnonneg,hzero,hdrift⟩ := hcert
  simp only [Nat.cast_ofNat,show (3 : ℝ)+1 = 4 from by norm_num] at hzero hdrift
  have hCo : 0 ≤ C o := by
    dsimp only [C]
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> norm_num [w,W]
  have hCx : C x = 3 := by norm_num [C,w,W,x,Fin.sum_univ_succ]
  have hlow : C x-C o < 4 := by rw [hCx]; linarith only [hCo]
  have hbad : ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) := by
    intro h
    exact hcycle h.1.isAcyclic
  have hsingle : law.weight {0} = (4 : ℝ)/27 := by
    norm_num [law,independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {0,1} = (2 : ℝ)/27 := by
    norm_num [law,independentBitLaw,mutationMaskWeight]
  have hδ : δ = (2 : ℝ)/27 := by
    change min (law.weight {0}) (law.weight {0,1}) = (2 : ℝ)/27
    rw [hsingle,hpair]
    norm_num
  have hη : η = (1 : ℝ)/27 := by
    dsimp only [η]
    rw [hδ,hsingle]
    norm_num [s]
  have hηlt : η < δ := by rw [hη,hδ]; norm_num
  have hoT : (edgeSubsetGraph ends o).IsTree ∧ C o ≤ C o+(3 : ℝ) := by
    refine ⟨ho,?_⟩
    exact le_add_of_nonneg_right (by norm_num)
  have hFo : F o o = 0 := (hzero o ho.connected).mpr hoT
  have hd := hdrift x hconn hbad
  change η ≤ F o x-expectedValueAfter P (F o) x at hd
  rw [hη] at hd
  refine ⟨o,ho,hopt,?_⟩
  change 0 ≤ C o ∧ C x-C o < 4 ∧ ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) ∧ η = (1 : ℝ)/27 ∧ η < δ ∧ F o o = 0 ∧
    (1 : ℝ)/27 ≤ F o x-expectedValueAfter P (F o) x
  exact ⟨hCo,hlow,hbad,hη,hηlt,hFo,hd⟩

-- Zero-singleton boundary:active cyclic parent,eta0,no finite-runtime claim.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun _ => 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun _ => true
    let law := uniformTwoBitLaw (m := 3) (by decide)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let δ := min (law.weight {0}) (law.weight {0,1})
    let s : ℝ := 4
    let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
    let η := min δ (law.weight {0}/s)
    let F := fun (o z : BitString 3) =>
      if (edgeSubsetGraph ends z).Connected ∧
        ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(3 : ℝ))
      then f (C z-C o) else 0
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧
      ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) ∧ η = 0 ∧ δ = 0 ∧ F o o = 0 ∧
        (0 : ℝ) ≤ F o x-expectedValueAfter P (F o) x := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun _ => 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun _ => true
  let law := uniformTwoBitLaw (m := 3) (by decide)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let δ := min (law.weight {0}) (law.weight {0,1})
  let s : ℝ := 4
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  let η := min δ (law.weight {0}/s)
  let F := fun (o z : BitString 3) =>
    if (edgeSubsetGraph ends z).Connected ∧
      ¬ ((edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(3 : ℝ))
    then f (C z-C o) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hconn
  obtain ⟨o,ho,_hopt,hcert⟩ := edgeSubset_exists_integer_threshold_potential_drift
    ends hends hnoloop W (by intro i; norm_num [W])
    100 (by norm_num [W,Fin.sum_univ_succ]) law 0 1 (by decide) hambient 3
  obtain ⟨_hnonneg,hzero,hdrift⟩ := hcert
  simp only [Nat.cast_ofNat,show (3 : ℝ)+1 = 4 from by norm_num] at hzero hdrift
  have hbad : ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) := by
    intro h
    exact hcycle h.1.isAcyclic
  have hsingle : law.weight ({0} : MutationMask 3) = 0 := by
    rw [uniformTwoBitLaw_weight]
    norm_num
  have hδ : δ = 0 := by
    change min (law.weight {0}) (law.weight {0,1}) = 0
    rw [hsingle]
    exact min_eq_left (law.weight_nonneg _)
  have hη : η = 0 := by
    simp only [η,hδ,hsingle,zero_div,min_self]
  have hoT : (edgeSubsetGraph ends o).IsTree ∧ C o ≤ C o+(3 : ℝ) := by
    refine ⟨ho,?_⟩
    exact le_add_of_nonneg_right (by norm_num)
  have hFo : F o o = 0 := (hzero o ho.connected).mpr hoT
  have hd := hdrift x hconn hbad
  change η ≤ F o x-expectedValueAfter P (F o) x at hd
  rw [hη] at hd
  refine ⟨o,ho,?_⟩
  change ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o+(3 : ℝ)) ∧ η = 0 ∧ δ = 0 ∧ F o o = 0 ∧
    (0 : ℝ) ≤ F o x-expectedValueAfter P (F o) x
  exact ⟨hbad,hη,hδ,hFo,hd⟩





/-- info: @edgeSubset_integer_threshold_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  0 < law.weight {i} →
                    0 < law.weight {i, j} →
                      (edgeSubsetGraph ends fun x => true).Connected →
                        ∀ (k : ℕ),
                          have w := fun i => ↑(W i);
                          have C := fun z => ∑ i, if z i = true then w i else 0;
                          have P := law.transition (edgeSubsetFitness ends w penalty);
                          let J := edgeSubset_queryTransition ends w penalty law;
                          have s := ↑k + 1;
                          have η := min (min (law.weight {i}) (law.weight {i, j})) (law.weight {i} / s);
                          ∃ o,
                            (edgeSubsetGraph ends o).IsTree ∧
                              (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                ∃ wmax,
                                  (∃ i, w i = wmax) ∧
                                    (∀ (i : Fin m), w i ≤ wmax) ∧
                                      ∀ (x : BitString m),
                                        (edgeSubsetGraph ends x).IsTree →
                                          have R :=
                                            if C x ≤ C o + ↑k then 0
                                            else η⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / s));
                                          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                              ENNReal.ofReal R ∧
                                            runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                  (x, x) ≤
                                                ENNReal.ofReal R ∧
                                              ∫⁻ (path : ℕ → BitString m × BitString m),
                                                  transitionTrajectoryFirstHittingTime
                                                      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                      path +
                                                    1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                                ENNReal.ofReal R + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_integer_threshold_query_runtime_bound

-- One graph tests calibrated k1,uncalibrated k3,and already-hit k100.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
      else if k = 3 then (27 : ℝ)*(1+Real.log (5/2)) else 0
    ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
      ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k)+1 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
    else if k = 3 then (27 : ℝ)*(1+Real.log (5/2)) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  have hsingle : law.weight {0} = (4 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {0,1} = (2 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hspos : 0 < law.weight {0} := by rw [hsingle]; norm_num
  have hppos : 0 < law.weight {0,1} := by rw [hpair]; norm_num
  change ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k)+1 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_query_runtime_bound ends hends hnoloop W hw
      100 hp law 0 1 (by decide) hspos hppos hambient k
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hcononneg : 0 ≤ C o := by
    dsimp only [C]
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : o i = true
    · simp only [hz,if_true]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · simp [hz]
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let η := fun k : ℕ => min (min (law.weight {0}) (law.weight {0,1})) (law.weight {0}/((k : ℝ)+1))
  let R := fun start : BitString 3 => if C start ≤ C o+k then 0 else
    (η k)⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ ENNReal.ofReal (R x)+1 at he
  have hRx : R x = K k := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_one,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hn : ¬ C x ≤ C o+(3 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_pos hh]
      norm_num [K]
  rw [hRx] at hs hr he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 3 × BitString 3) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he,hos0,hor0,he1⟩




/-- info: @edgeSubset_independent_integer_threshold_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ k ≤ m - 2,
                    have w := fun i => ↑(W i);
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    let p := 1 / ↑m;
                    have law := independentBitLaw p ⋯ ⋯;
                    have P := law.transition (edgeSubsetFitness ends w penalty);
                    let J := edgeSubset_queryTransition ends w penalty law;
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ∃ wmax,
                            (∃ i, w i = wmax) ∧
                              (∀ (i : Fin m), w i ≤ wmax) ∧
                                ∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).IsTree →
                                    have R :=
                                      if C x ≤ C o + ↑k then 0
                                      else
                                        ↑m ^ 2 / (1 - p) ^ (m - 2) *
                                          (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                        ENNReal.ofReal R ∧
                                      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                          ENNReal.ofReal R ∧
                                        ∫⁻ (path : ℕ → BitString m × BitString m),
                                            transitionTrajectoryFirstHittingTime
                                                {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) path +
                                              1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                          ENNReal.ofReal R + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_integer_threshold_query_runtime_bound


/-- info: @edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 4 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    (k + 1) * (3 * m - 2) ≤ m * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            ENNReal.ofReal R + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound

-- Actual independent m3,k1 source coefficient;active initial tree and exact optimizer0/1.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let p : ℝ := 1/((3 : ℕ) : ℝ)
    let law := independentBitLaw (n := 3) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (27/2 : ℝ)*(1+Real.log 5)
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧ C o+1 < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K+1 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let p : ℝ := 1/((3 : ℕ) : ℝ)
  let law := independentBitLaw (n := 3) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (27/2 : ℝ)*(1+Real.log 5)
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_integer_threshold_query_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) hambient 1 (by decide)
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hbad : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (((3 : ℕ) : ℝ)^2/(1-p)^(3-2))
  let R := fun start : BitString 3 => if C start ≤ C o+1 then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/2))
  have hb := hbounds x htree
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hb
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ ENNReal.ofReal (R x)+1 at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hoB
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(1 : ℝ) := le_add_of_nonneg_right (by norm_num)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 3 × BitString 3) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩

-- Actual zero-to-two m7,k1 source coefficient;active initial tree and exact optimizer0/1.
example :
    let ends : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
    let W : Fin 7 → ℤ := fun i => if i.val = 0 ∨ i.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 7 => ∑ i, if z i then w i else 0
    let x : BitString 7 := fun i => decide (i.val < 3 ∨ i.val = 6)
    let p : ℝ := 1/((7 : ℕ) : ℝ)
    let law := zeroToTwoBitLaw (m := 7) (by decide) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 7) =>
      ∫⁻ path : ℕ → (BitString 7 × BitString 7),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (5764801/147744 : ℝ)*(1+Real.log 4)
    ∃ o : BitString 7, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 4 ∧ C o+1 < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K+1 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
  let W : Fin 7 → ℤ := fun i => if i.val = 0 ∨ i.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 7 => ∑ i, if z i then w i else 0
  let x : BitString 7 := fun i => decide (i.val < 3 ∨ i.val = 6)
  let p : ℝ := 1/((7 : ℕ) : ℝ)
  let law := zeroToTwoBitLaw (m := 7) (by decide) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 7) =>
    ∫⁻ path : ℕ → (BitString 7 × BitString 7),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (5764801/147744 : ℝ)*(1+Real.log 4)
  let y : BitString 7 := fun i => decide (i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have hstar : edgeSubsetGraph ends x = SimpleGraph.starGraph (0 : Fin 5) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.starGraph_adj,Fin.exists_fin_succ] <;> decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    rw [hstar]
    exact SimpleGraph.isTree_starGraph (0 : Fin 5)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply htree.connected.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  have hy02 : (edgeSubsetGraph ends y).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy12 : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy23 : (edgeSubsetGraph ends y).Adj 2 3 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy04 : (edgeSubsetGraph ends y).Adj 0 4 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy02.reachable.trans hy12.symm.reachable
    · exact hy02.reachable
    · exact hy02.reachable.trans hy23.reachable
    · exact hy04.reachable
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 4 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) hambient 1 (by decide)
  have hco : C o ≤ 4 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hbad : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hcx,hco]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 7)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (p^2*(1-p)^(7-2)+(1-p)^7*(2/((((7 : ℕ) : ℝ))*(((7 : ℕ) : ℝ)-1))))⁻¹
  let R := fun start : BitString 7 => if C start ≤ C o+1 then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 5)-1 : ℕ) : ℝ)*wmax)/2))
  have hb := hbounds x htree
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hb
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ ENNReal.ofReal (R x)+1 at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hoB
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(1 : ℝ) := le_add_of_nonneg_right (by norm_num)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 7 × BitString 7) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 7 × BitString 7)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 7 × BitString 7),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩



/-- info: @edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m) (hsmall : m ≤ 3),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    have w := fun i => ↑(W i);
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    let p := 1 / ↑m;
                    have law := zeroToTwoBitLaw hm p ⋯ ⋯;
                    have P := law.transition (edgeSubsetFitness ends w penalty);
                    let J := edgeSubset_queryTransition ends w penalty law;
                    have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ∃ wmax,
                            (∃ i, w i = wmax) ∧
                              (∀ (i : Fin m), w i ≤ wmax) ∧
                                ∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).IsTree →
                                    have R :=
                                      if C x ≤ C o + ↑k then 0
                                      else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                        ENNReal.ofReal R ∧
                                      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                          ENNReal.ofReal R ∧
                                        ∫⁻ (path : ℕ → BitString m × BitString m),
                                            transitionTrajectoryFirstHittingTime
                                                {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) path +
                                              1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                          ENNReal.ofReal R + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound

-- Actual zero-to-two m3,k<=3 pair coefficient;active tree and exact optimizer0/1.
example (k : ℕ) (hk : k ≤ 3) :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let p : ℝ := 1/((3 : ℕ) : ℝ)
    let law := zeroToTwoBitLaw (m := 3) (by decide) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (81/14 : ℝ)*(1+Real.log (10/((k : ℝ)+1)))
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧ C o+(k : ℝ) < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K+1 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let p : ℝ := 1/((3 : ℕ) : ℝ)
  let law := zeroToTwoBitLaw (m := 3) (by decide) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (81/14 : ℝ)*(1+Real.log (10/((k : ℝ)+1)))
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) (by decide) hambient k
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hbad : ¬ C x ≤ C o+(k : ℝ) := by linarith only [hcx,hco,hkR]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (p^2*(1-p)^(3-2)+(1-p)^3*(2/((((3 : ℕ) : ℝ))*(((3 : ℕ) : ℝ)-1))))⁻¹
  let R := fun start : BitString 3 => if C start ≤ C o+(k : ℝ) then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  have hb := hbounds x htree
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ ENNReal.ofReal (R x)+1 at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 3 × BitString 3) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩

-- Actual two-edge path: every natural threshold retains optimizer query0/physical1.
example (k : ℕ) :
    let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
    let x : BitString 2 := fun _ => true
    let W : Fin 2 → ℤ := fun i => if i.val = 1 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 2 => ∑ i, if z i then w i else 0
    let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (opt start : BitString 2) =>
      ∫⁻ path : ℕ → (BitString 2 × BitString 2),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    ∃ opt : BitString 2, (edgeSubsetGraph ends opt).IsTree ∧ C opt ≤ C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt+(k : ℝ)} opt = 0 ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (opt,opt) = 0 ∧
      E opt opt = 1 := by
  classical
  let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
  let x : BitString 2 := fun _ => true
  let W : Fin 2 → ℤ := fun k => if k.val = 1 then 2 else 1
  let w := fun k => (W k : ℝ)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hW : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w,W]
  let C := fun z : BitString 2 => ∑ k, if z k then w k else 0
  let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (opt start : BitString 2) =>
    ∫⁻ path : ℕ → (BitString 2 × BitString 2),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let P := law.transition (edgeSubsetFitness ends w 100)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hconn
  obtain ⟨opt,hop,hmin,wmax,_hatt,_hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound ends hends hnoloop W hW
      100 hp (by decide) (by decide) hambient k
  have hcost : C opt ≤ C x := hmin x hconn
  obtain ⟨hs,hr,_he⟩ := hbounds opt hop
  have htarget : C opt ≤ C opt+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  let p2 : ℝ := 1/((2 : ℕ) : ℝ)
  let q2 : ℝ := p2^2*(1-p2)^(2-2)+(1-p2)^2*(2/(((2 : ℕ) : ℝ)*(((2 : ℕ) : ℝ)-1)))
  let r : ℝ := if C opt ≤ C opt+(k : ℝ) then 0 else
    q2⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt+(k : ℝ)} opt ≤ ENNReal.ofReal r at hs
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (opt,opt) ≤ ENNReal.ofReal r at hr
  have hr0 : r = 0 := if_pos htarget
  rw [hr0,ENNReal.ofReal_zero] at hs hr
  refine ⟨opt,hop,hcost,le_antisymm hs bot_le,le_antisymm hr bot_le,?_⟩
  let Q : Set (BitString 2 × BitString 2) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)}
  have hmem : (opt,opt) ∈ Q := ⟨hop,htarget⟩
  have hzero (path : ℕ → (BitString 2 × BitString 2)) :
      transitionTrajectoryFirstHittingTime Q (opt,opt) path = 0 := by
    have he : ∃ n, transitionTrajectoryState (opt,opt) path n ∈ Q := ⟨0,hmem⟩
    rw [transitionTrajectoryFirstHittingTime,dif_pos he]
    have hf : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he hmem)
    rw [hf]
    norm_num
  change (∫⁻ path : ℕ → (BitString 2 × BitString 2),
    transitionTrajectoryFirstHittingTime Q (opt,opt) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (opt,opt)) = 1
  simp_rw [hzero,zero_add]
  simp


/-- info: @edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m) (hsmall : m ≤ 3),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    have w := fun i => ↑(W i);
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    let p := 1 / ↑m;
                    have law := zeroToTwoBitLaw hm p ⋯ ⋯;
                    have P := law.transition (edgeSubsetFitness ends w penalty);
                    let J := edgeSubset_queryTransition ends w penalty law;
                    have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ∃ wmax,
                            (∃ i, w i = wmax) ∧
                              (∀ (i : Fin m), w i ≤ wmax) ∧
                                ∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).IsTree →
                                    have R :=
                                      if C x ≤ C o + ↑k then 0
                                      else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                        ENNReal.ofReal R ∧
                                      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                          ENNReal.ofReal R ∧
                                        ∫⁻ (path : ℕ → BitString m × BitString m),
                                            transitionTrajectoryFirstHittingTime
                                                {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) path +
                                              1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                          if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound

-- Actual m3,k<=3 source pair PHYSICAL budget,without external initialization+1.
example (k : ℕ) (hk : k ≤ 3) :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let p : ℝ := 1/((3 : ℕ) : ℝ)
    let law := zeroToTwoBitLaw (m := 3) (by decide) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (81/14 : ℝ)*(1+Real.log (10/((k : ℝ)+1)))
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧ C o+(k : ℝ) < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let p : ℝ := 1/((3 : ℕ) : ℝ)
  let law := zeroToTwoBitLaw (m := 3) (by decide) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (81/14 : ℝ)*(1+Real.log (10/((k : ℝ)+1)))
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) (by decide) hambient k
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hbad : ¬ C x ≤ C o+(k : ℝ) := by linarith only [hcx,hco,hkR]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (p^2*(1-p)^(3-2)+(1-p)^3*(2/((((3 : ℕ) : ℝ))*(((3 : ℕ) : ℝ)-1))))⁻¹
  let R := fun start : BitString 3 => if C start ≤ C o+(k : ℝ) then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  have hb := hbounds x htree
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ if C x ≤ C o+(k : ℝ) then 1 else ENNReal.ofReal (R x) at he
  rw [if_neg hbad] at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 3 × BitString 3) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩

-- Actual two-edge path: every natural threshold retains optimizer query0/physical1.
example (k : ℕ) :
    let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
    let x : BitString 2 := fun _ => true
    let W : Fin 2 → ℤ := fun i => if i.val = 1 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 2 => ∑ i, if z i then w i else 0
    let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (opt start : BitString 2) =>
      ∫⁻ path : ℕ → (BitString 2 × BitString 2),
        transitionTrajectoryFirstHittingTime
          {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    ∃ opt : BitString 2, (edgeSubsetGraph ends opt).IsTree ∧ C opt ≤ C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt+(k : ℝ)} opt = 0 ∧
      runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (opt,opt) = 0 ∧
      E opt opt = 1 := by
  classical
  let ends : Fin 2 → Fin 3 × Fin 3 := ![(0,1),(1,2)]
  let x : BitString 2 := fun _ => true
  let W : Fin 2 → ℤ := fun k => if k.val = 1 then 2 else 1
  let w := fun k => (W k : ℝ)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by
    intro k
    fin_cases k <;> decide
  have h01 : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h12 : (edgeSubsetGraph ends x).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconn : (edgeSubsetGraph ends x).Connected := by
    constructor
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hfin : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((1 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hfc : ({s((0 : Fin 3),1),s((1 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hfin,hfc]
    norm_num
  have hW : ∀ k, 0 < W k := by
    intro k
    dsimp only [W]
    split_ifs <;> norm_num
  have hp : (∑ k, w k) < (100 : ℝ) := by
    simp only [Fin.sum_univ_succ]
    norm_num [w,W]
  let C := fun z : BitString 2 => ∑ k, if z k then w k else 0
  let law := zeroToTwoBitLaw (m := 2) (by decide) (1/((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (opt start : BitString 2) =>
    ∫⁻ path : ℕ → (BitString 2 × BitString 2),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let P := law.transition (edgeSubsetFitness ends w 100)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hconn
  obtain ⟨opt,hop,hmin,wmax,_hatt,_hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound ends hends hnoloop W hW
      100 hp (by decide) (by decide) hambient k
  have hcost : C opt ≤ C x := hmin x hconn
  obtain ⟨hs,hr,heval⟩ := hbounds opt hop
  have htarget : C opt ≤ C opt+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  let p2 : ℝ := 1/((2 : ℕ) : ℝ)
  let q2 : ℝ := p2^2*(1-p2)^(2-2)+(1-p2)^2*(2/(((2 : ℕ) : ℝ)*(((2 : ℕ) : ℝ)-1)))
  let r : ℝ := if C opt ≤ C opt+(k : ℝ) then 0 else
    q2⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C opt+(k : ℝ)} opt ≤ ENNReal.ofReal r at hs
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)} (opt,opt) ≤ ENNReal.ofReal r at hr
  change E opt opt ≤ if C opt ≤ C opt+(k : ℝ) then 1 else ENNReal.ofReal r at heval
  rw [if_pos htarget] at heval
  have hr0 : r = 0 := if_pos htarget
  rw [hr0,ENNReal.ofReal_zero] at hs hr
  refine ⟨opt,hop,hcost,le_antisymm hs bot_le,le_antisymm hr bot_le,?_⟩
  let Q : Set (BitString 2 × BitString 2) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C opt+(k : ℝ)}
  have hmem : (opt,opt) ∈ Q := ⟨hop,htarget⟩
  have hzero (path : ℕ → (BitString 2 × BitString 2)) :
      transitionTrajectoryFirstHittingTime Q (opt,opt) path = 0 := by
    have he : ∃ n, transitionTrajectoryState (opt,opt) path n ∈ Q := ⟨0,hmem⟩
    rw [transitionTrajectoryFirstHittingTime,dif_pos he]
    have hf : Nat.find he = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' he hmem)
    rw [hf]
    norm_num
  have hexact : E opt opt = 1 := by
    change (∫⁻ path : ℕ → (BitString 2 × BitString 2),
      transitionTrajectoryFirstHittingTime Q (opt,opt) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (opt,opt)) = 1
    simp_rw [hzero,zero_add]
    simp
  exact le_antisymm heval hexact.ge


/-- info: @edgeSubset_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  0 < law.weight {i} →
                    0 < law.weight {i, j} →
                      (edgeSubsetGraph ends fun x => true).Connected →
                        ∀ (k : ℕ),
                          have w := fun i => ↑(W i);
                          have C := fun z => ∑ i, if z i = true then w i else 0;
                          have P := law.transition (edgeSubsetFitness ends w penalty);
                          let J := edgeSubset_queryTransition ends w penalty law;
                          have s := ↑k + 1;
                          have η := min (min (law.weight {i}) (law.weight {i, j})) (law.weight {i} / s);
                          ∃ o,
                            (edgeSubsetGraph ends o).IsTree ∧
                              (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                ∃ wmax,
                                  (∃ i, w i = wmax) ∧
                                    (∀ (i : Fin m), w i ≤ wmax) ∧
                                      ∀ (x : BitString m),
                                        (edgeSubsetGraph ends x).IsTree →
                                          have R :=
                                            if C x ≤ C o + ↑k then 0
                                            else η⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / s));
                                          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                              ENNReal.ofReal R ∧
                                            runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                  (x, x) ≤
                                                ENNReal.ofReal R ∧
                                              ∫⁻ (path : ℕ → BitString m × BitString m),
                                                  transitionTrajectoryFirstHittingTime
                                                      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                      path +
                                                    1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                                if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_integer_threshold_physical_runtime_bound


/-- info: @edgeSubset_independent_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ k ≤ m - 2,
                    have w := fun i => ↑(W i);
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    let p := 1 / ↑m;
                    have law := independentBitLaw p ⋯ ⋯;
                    have P := law.transition (edgeSubsetFitness ends w penalty);
                    let J := edgeSubset_queryTransition ends w penalty law;
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ∃ wmax,
                            (∃ i, w i = wmax) ∧
                              (∀ (i : Fin m), w i ≤ wmax) ∧
                                ∀ (x : BitString m),
                                  (edgeSubsetGraph ends x).IsTree →
                                    have R :=
                                      if C x ≤ C o + ↑k then 0
                                      else
                                        ↑m ^ 2 / (1 - p) ^ (m - 2) *
                                          (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                        ENNReal.ofReal R ∧
                                      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                          ENNReal.ofReal R ∧
                                        ∫⁻ (path : ℕ → BitString m × BitString m),
                                            transitionTrajectoryFirstHittingTime
                                                {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) path +
                                              1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                          if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_integer_threshold_physical_runtime_bound


/-- info: @edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 4 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    (k + 1) * (3 * m - 2) ≤ m * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound

-- One graph tests calibrated k1,uncalibrated k3,and already-hit k100.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
      else if k = 3 then (27 : ℝ)*(1+Real.log (5/2)) else 0
    ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
      ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ (if k = 100 then 1 else ENNReal.ofReal (K k)) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
    else if k = 3 then (27 : ℝ)*(1+Real.log (5/2)) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  have hsingle : law.weight {0} = (4 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {0,1} = (2 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hspos : 0 < law.weight {0} := by rw [hsingle]; norm_num
  have hppos : 0 < law.weight {0,1} := by rw [hpair]; norm_num
  change ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ (if k = 100 then 1 else ENNReal.ofReal (K k)) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp law 0 1 (by decide) hspos hppos hambient k
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hcononneg : 0 ≤ C o := by
    dsimp only [C]
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : o i = true
    · simp only [hz,if_true]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · simp [hz]
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let η := fun k : ℕ => min (min (law.weight {0}) (law.weight {0,1})) (law.weight {0}/((k : ℝ)+1))
  let R := fun start : BitString 3 => if C start ≤ C o+k then 0 else
    (η k)⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hRx : R x = K k := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_one,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hn : ¬ C x ≤ C o+(3 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_pos hh]
      norm_num [K]
  rw [hRx] at hs hr he
  have htag : (C x ≤ C o+k) ↔ k = 100 := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      norm_num [hn]
    · have hn : ¬ C x ≤ C o+(3 : ℝ) := by linarith only [hgap]
      norm_num [hn]
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      norm_num [hh]
  simp only [htag] at he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 3 × BitString 3) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he,hos0,hor0,he1⟩



-- Actual independent m3,k1 source coefficient;active initial tree and exact optimizer0/1.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let p : ℝ := 1/((3 : ℕ) : ℝ)
    let law := independentBitLaw (n := 3) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (27/2 : ℝ)*(1+Real.log 5)
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧ C o+1 < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let p : ℝ := 1/((3 : ℕ) : ℝ)
  let law := independentBitLaw (n := 3) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (27/2 : ℝ)*(1+Real.log 5)
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_integer_threshold_physical_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) hambient 1 (by decide)
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hbad : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (((3 : ℕ) : ℝ)^2/(1-p)^(3-2))
  let R := fun start : BitString 3 => if C start ≤ C o+1 then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/2))
  have hb := hbounds x htree
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hb
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ if C x ≤ C o+1 then 1 else ENNReal.ofReal (R x) at he
  rw [if_neg hbad] at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hoB
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(1 : ℝ) := le_add_of_nonneg_right (by norm_num)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 3 × BitString 3) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩

-- Actual zero-to-two m7,k1 source coefficient;active initial tree and exact optimizer0/1.
example :
    let ends : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
    let W : Fin 7 → ℤ := fun i => if i.val = 0 ∨ i.val = 2 then 2 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 7 => ∑ i, if z i then w i else 0
    let x : BitString 7 := fun i => decide (i.val < 3 ∨ i.val = 6)
    let p : ℝ := 1/((7 : ℕ) : ℝ)
    let law := zeroToTwoBitLaw (m := 7) (by decide) p (by norm_num [p]) (by norm_num [p])
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 7) =>
      ∫⁻ path : ℕ → (BitString 7 × BitString 7),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K : ℝ := (5764801/147744 : ℝ)*(1+Real.log 4)
    ∃ o : BitString 7, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 4 ∧ C o+1 < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal K ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal K ∧
      E o x ≤ ENNReal.ofReal K ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) = 0 ∧ E o o = 1 := by
  classical
  let ends : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]
  let W : Fin 7 → ℤ := fun i => if i.val = 0 ∨ i.val = 2 then 2 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 7 => ∑ i, if z i then w i else 0
  let x : BitString 7 := fun i => decide (i.val < 3 ∨ i.val = 6)
  let p : ℝ := 1/((7 : ℕ) : ℝ)
  let law := zeroToTwoBitLaw (m := 7) (by decide) p (by norm_num [p]) (by norm_num [p])
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 7) =>
    ∫⁻ path : ℕ → (BitString 7 × BitString 7),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K : ℝ := (5764801/147744 : ℝ)*(1+Real.log 4)
  let y : BitString 7 := fun i => decide (i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have hstar : edgeSubsetGraph ends x = SimpleGraph.starGraph (0 : Fin 5) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.starGraph_adj,Fin.exists_fin_succ] <;> decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    rw [hstar]
    exact SimpleGraph.isTree_starGraph (0 : Fin 5)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply htree.connected.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  have hy02 : (edgeSubsetGraph ends y).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy12 : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy23 : (edgeSubsetGraph ends y).Adj 2 3 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hy04 : (edgeSubsetGraph ends y).Adj 0 4 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy02.reachable.trans hy12.symm.reachable
    · exact hy02.reachable
    · exact hy02.reachable.trans hy23.reachable
    · exact hy04.reachable
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 4 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound ends hends hnoloop W hw 100 hp
      (by decide) hambient 1 (by decide)
  have hco : C o ≤ 4 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hbad : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hcx,hco]
  have hwm : wmax = 2 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 7)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := (p^2*(1-p)^(7-2)+(1-p)^7*(2/((((7 : ℕ) : ℝ))*(((7 : ℕ) : ℝ)-1))))⁻¹
  let R := fun start : BitString 7 => if C start ≤ C o+1 then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 5)-1 : ℕ) : ℝ)*wmax)/2))
  have hb := hbounds x htree
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hb
  obtain ⟨hs,hr,he⟩ := hb
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x ≤ if C x ≤ C o+1 then 1 else ENNReal.ofReal (R x) at he
  rw [if_neg hbad] at he
  have hR : R x = K := by
    dsimp only [R]
    rw [if_neg hbad]
    norm_num [coeff,p,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hs hr he
  have hoB := hbounds o ho
  simp only [Nat.cast_one,show (1 : ℝ)+1 = 2 from by norm_num] at hoB
  obtain ⟨hos,hor,_hoe⟩ := hoB
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+1} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hop : C o ≤ C o+(1 : ℝ) := le_add_of_nonneg_right (by norm_num)
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have he1 : E o o = 1 := by
    let T : Set (BitString 7 × BitString 7) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+1}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 7 × BitString 7)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 7 × BitString 7),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,lt_of_not_ge hbad,hs,hr,he,le_antisymm hos bot_le,le_antisymm hor bot_le,he1⟩


/-- info: @edgeSubset_exists_positive_tree_return_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  0 < law.weight {i} →
                    0 < law.weight {i, j} →
                      (edgeSubsetGraph ends fun x => true).Connected →
                        ∀ (k : ℕ),
                          have w := fun i => ↑(W i);
                          have C := fun z => ∑ i, if z i = true then w i else 0;
                          let P := law.transition (edgeSubsetFitness ends w penalty);
                          have s := ↑k + 1;
                          have η := min (min (law.weight {i}) (law.weight {i, j})) (law.weight {i} / s);
                          have σ := fun path =>
                            1 +
                              transitionTrajectoryFirstHittingTime {z | (edgeSubsetGraph ends z).IsTree} (path 1)
                                (transitionTrajectoryShift path);
                          Measurable σ ∧
                            ∃ o,
                              (edgeSubsetGraph ends o).IsTree ∧
                                (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                  ∃ wmax,
                                    (∃ i, w i = wmax) ∧
                                      (∀ (i : Fin m), w i ≤ wmax) ∧
                                        ∀ (x : BitString m),
                                          (edgeSubsetGraph ends x).IsTree →
                                            C o + ↑k < C x →
                                              have K := η⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / s));
                                              (∀ (path : ℕ → BitString m),
                                                  1 ≤ σ path ∧
                                                    σ path ≤
                                                      transitionTrajectoryFirstHittingTime
                                                        {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x path) ∧
                                                ∫⁻ (path : ℕ → BitString m), σ path ∂transitionTrajectoryMeasure P ⋯ x ≤
                                                    ENNReal.ofReal K ∧
                                                  ∀ᵐ (path : ℕ → BitString m) ∂transitionTrajectoryMeasure P ⋯ x,
                                                    σ path < ∞ -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_positive_tree_return_bound


-- Actual dense zero-to-two path:Tree -> low-gap cycle -> larger cycle -> Tree.
example :
    let ends : Fin 8 → Fin 5 × Fin 5 := ![(0,1),(0,2),(1,2),(2,3),(0,3),(1,3),(3,4),(1,4)]
    let W : Fin 8 → ℤ := ![1,1,1,2,1,1,1,10]
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 8 => ∑ i, if z i then w i else 0
    let x : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 7)
    let a : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 6)
    let b : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6)
    let y : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 6)
    let path := fun n : ℕ => if n = 0 then x else if n = 1 then a else if n = 2 then b else y
    let law := zeroToTwoBitLaw (m := 8) (by decide) (1/8 : ℝ) (by norm_num) (by norm_num)
    let fit := edgeSubsetFitness ends w 100
    let P := law.transition fit
    let σ := fun p : ℕ → BitString 8 => 1+transitionTrajectoryFirstHittingTime
      {z | (edgeSubsetGraph ends z).IsTree} (p 1) (transitionTrajectoryShift p)
    let K : ℝ := (134217728/823543 : ℝ)*(1+Real.log 5)
    ∃ o : BitString 8, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 4 ∧ C o+7 < C x ∧
      Measurable σ ∧
      (∫⁻ p : ℕ → BitString 8, σ p
        ∂transitionTrajectoryMeasure P (law.transition_stochastic fit) x) ≤ ENNReal.ofReal K ∧
      (∀ᵐ p : ℕ → BitString 8 ∂transitionTrajectoryMeasure P (law.transition_stochastic fit) x, σ p < ⊤) ∧
      0 < P x a ∧ 0 < P a b ∧ 0 < P b y ∧
      ¬ (edgeSubsetGraph ends a).IsTree ∧ ¬ (edgeSubsetGraph ends b).IsTree ∧
      C a ≤ C o+7 ∧ C b ≤ C o+7 ∧ C a = C b ∧
      (edgeSubsetGraph ends a).edgeFinset.card < (edgeSubsetGraph ends b).edgeFinset.card ∧
      σ path = 3 ∧ σ path ≤ transitionTrajectoryFirstHittingTime
        {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+7} x path := by
  classical
  let ends : Fin 8 → Fin 5 × Fin 5 := ![(0,1),(0,2),(1,2),(2,3),(0,3),(1,3),(3,4),(1,4)]
  let W : Fin 8 → ℤ := ![1,1,1,2,1,1,1,10]
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 8 => ∑ i, if z i then w i else 0
  let x : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 7)
  let a : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 6)
  let b : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6)
  let y : BitString 8 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 6)
  let path := fun n : ℕ => if n = 0 then x else if n = 1 then a else if n = 2 then b else y
  let law := zeroToTwoBitLaw (m := 8) (by decide) (1/8 : ℝ) (by norm_num) (by norm_num)
  let fit := edgeSubsetFitness ends w 100
  let P := law.transition fit
  let U : Set (BitString 8) := {z | (edgeSubsetGraph ends z).IsTree}
  let σ := fun p : ℕ → BitString 8 => 1+transitionTrajectoryFirstHittingTime U (p 1) (transitionTrajectoryShift p)
  let μ := transitionTrajectoryMeasure P (law.transition_stochastic fit) x
  let K : ℝ := (134217728/823543 : ℝ)*(1+Real.log 5)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hW : ∀ i, 0 < W i := by intro i; fin_cases i <;> norm_num [W]
  have hpen : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcostx : C x = 14 := by norm_num [C,x,w,W,Fin.sum_univ_succ]; norm_num [Fin.ext_iff]
  have hcostA : C a = 6 := by norm_num [C,a,w,W,Fin.sum_univ_succ]
  have hcostB : C b = 6 := by norm_num [C,b,w,W,Fin.sum_univ_succ]
  have hcostY : C y = 4 := by norm_num [C,y,w,W,Fin.sum_univ_succ]; norm_num [Fin.ext_iff]
  have hadj (z : BitString 8) (i : Fin 8) (hz : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hz,rfl⟩,hnoloop i⟩
  have hx01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
  have hx02 : (edgeSubsetGraph ends x).Adj 0 2 := hadj x 1 (by decide)
  have hx23 : (edgeSubsetGraph ends x).Adj 2 3 := hadj x 3 (by decide)
  have hx14 : (edgeSubsetGraph ends x).Adj 1 4 := hadj x 7 (by decide)
  have hconnX : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hx01.reachable
    · exact hx02.reachable
    · exact hx02.reachable.trans hx23.reachable
    · exact hx01.reachable.trans hx14.reachable
  have hy01 : (edgeSubsetGraph ends y).Adj 0 1 := hadj y 0 (by decide)
  have hy02 : (edgeSubsetGraph ends y).Adj 0 2 := hadj y 1 (by decide)
  have hy03 : (edgeSubsetGraph ends y).Adj 0 3 := hadj y 4 (by decide)
  have hy34 : (edgeSubsetGraph ends y).Adj 3 4 := hadj y 6 (by decide)
  have hconnY : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy01.reachable
    · exact hy02.reachable
    · exact hy03.reachable
    · exact hy03.reachable.trans hy34.reachable
  have ha01 : (edgeSubsetGraph ends a).Adj 0 1 := hadj a 0 (by decide)
  have ha02 : (edgeSubsetGraph ends a).Adj 0 2 := hadj a 1 (by decide)
  have ha23 : (edgeSubsetGraph ends a).Adj 2 3 := hadj a 3 (by decide)
  have ha34 : (edgeSubsetGraph ends a).Adj 3 4 := hadj a 6 (by decide)
  have hconnA : (edgeSubsetGraph ends a).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact ha01.reachable
    · exact ha02.reachable
    · exact ha02.reachable.trans ha23.reachable
    · exact ha02.reachable.trans ha23.reachable |>.trans ha34.reachable
  have hconnB : (edgeSubsetGraph ends b).Connected := by
    apply hconnY.mono
    intro u v huv
    rcases huv with ⟨⟨i,hi,he⟩,hne⟩
    have hb : b i = true := by fin_cases i <;> simp_all [y,b]
    exact ⟨⟨i,hb,he⟩,hne⟩
  have hcount (z : BitString 8) : Nat.card (edgeSubsetGraph ends z).edgeSet = oneCount z := by
    let S := {i : Fin 8 // z i = true}
    let G := edgeSubsetGraph ends z
    let f : S → G.edgeSet := fun i => ⟨s((ends i.val).1,(ends i.val).2),by
      change s((ends i.val).1,(ends i.val).2) ∈ (edgeSubsetGraph ends z).edgeSet
      rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨⟨i.val,i.property,rfl⟩,?_⟩
      simpa only [Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop i.val⟩
    have hi : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      apply hends
      exact congrArg Subtype.val h
    have hs : Function.Surjective f := by
      rintro ⟨e,he⟩
      change e ∈ (edgeSubsetGraph ends z).edgeSet at he
      rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i,hix,hei⟩ := he.1
      refine ⟨⟨i,hix⟩,?_⟩
      apply Subtype.ext
      exact hei
    calc
      _ = Nat.card S := (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm
      _ = oneCount z := by
        simp [S,Nat.card_eq_fintype_card,Fintype.card_subtype,oneCount,bitValue]
  have hcard_x : (edgeSubsetGraph ends x).edgeFinset.card = 4 := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,hcount]
    decide
  have hcard_y : (edgeSubsetGraph ends y).edgeFinset.card = 4 := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,hcount]
    decide
  have hcard_a : (edgeSubsetGraph ends a).edgeFinset.card = 5 := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,hcount]
    decide
  have hcard_b : (edgeSubsetGraph ends b).edgeFinset.card = 6 := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,hcount]
    decide
  have htreeX : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnX,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcard_x]
    norm_num
  have hnotA : ¬ (edgeSubsetGraph ends a).IsTree := by
    intro h
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcard_a] at hc
    norm_num at hc
  have hnotB : ¬ (edgeSubsetGraph ends b).IsTree := by
    intro h
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcard_b] at hc
    norm_num at hc
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hconnX.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  have hcomp (z : BitString 8) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI : Nonempty (Fin 5) := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have haccept (u v : BitString 8) (hu : (edgeSubsetGraph ends u).Connected)
      (hv : (edgeSubsetGraph ends v).Connected) (hc : C v ≤ C u) : Accepts fit u v := by
    change fit u ≤ fit v
    dsimp only [fit,edgeSubsetFitness]
    rw [hcomp u hu,hcomp v hv]
    simp only [Nat.cast_one,mul_one]
    change -(100+C u) ≤ -(100+C v)
    linarith only [hc]
  let M1 : MutationMask 8 := {2,6,7}
  let M2 : MutationMask 8 := {3,4,5}
  let M3 : MutationMask 8 := {2,5}
  have hm1 : mutateWithMask x M1 = a := by funext i; fin_cases i <;> decide
  have hm2 : mutateWithMask a M2 = b := by funext i; fin_cases i <;> decide
  have hm3 : mutateWithMask b M3 = y := by funext i; fin_cases i <;> decide
  have hs1 : selectedAfterMask fit x M1 = a := by
    change elitistSelect fit x (mutateWithMask x M1) = a
    rw [hm1]
    exact elitistSelect_of_accepts fit x a (haccept x a hconnX hconnA (by rw [hcostA,hcostx]; norm_num))
  have hs2 : selectedAfterMask fit a M2 = b := by
    change elitistSelect fit a (mutateWithMask a M2) = b
    rw [hm2]
    exact elitistSelect_of_accepts fit a b (haccept a b hconnA hconnB (by rw [hcostB,hcostA]))
  have hs3 : selectedAfterMask fit b M3 = y := by
    change elitistSelect fit b (mutateWithMask b M3) = y
    rw [hm3]
    exact elitistSelect_of_accepts fit b y (haccept b y hconnB hconnY (by rw [hcostY,hcostB]; norm_num))
  have hpositive (M : MutationMask 8) (hM : M.Nonempty) : 0 < law.weight M :=
    (zeroToTwoBitLaw_mask_probabilities (m := 8) (by decide) (1/8 : ℝ) (by norm_num) (by norm_num)).2
      (by norm_num) (by norm_num) M hM
  have htransition (u v : BitString 8) (M : MutationMask 8)
      (hs : selectedAfterMask fit u M = v) (hp : 0 < law.weight M) : 0 < P u v := by
    have hnon (N : MutationMask 8) : 0 ≤ if selectedAfterMask fit u N = v then law.weight N else 0 := by
      split_ifs
      · exact law.weight_nonneg N
      · exact le_rfl
    have hle : law.weight M ≤ P u v := by
      change law.weight M ≤ ∑ N, if selectedAfterMask fit u N = v then law.weight N else 0
      calc
        law.weight M = (if selectedAfterMask fit u M = v then law.weight M else 0) := by rw [if_pos hs]
        _ ≤ _ := Finset.single_le_sum (fun N _ => hnon N) (Finset.mem_univ M)
    exact hp.trans_le hle
  have hxa : 0 < P x a := htransition x a M1 hs1 (hpositive M1 ⟨2,by simp [M1]⟩)
  have hab : 0 < P a b := htransition a b M2 hs2 (hpositive M2 ⟨3,by simp [M2]⟩)
  have hby : 0 < P b y := htransition b y M3 hs3 (hpositive M3 ⟨2,by simp [M3]⟩)
  have hsingle : law.weight {0} = (823543 : ℝ)/16777216 := by
    rw [(zeroToTwoBitLaw_mask_probabilities (m := 8) (by decide) (1/8 : ℝ) (by norm_num) (by norm_num)).1]
    norm_num
  have hpair : law.weight {0,1} = (1294139 : ℝ)/67108864 := by
    rw [(zeroToTwoBitLaw_mask_probabilities (m := 8) (by decide) (1/8 : ℝ) (by norm_num) (by norm_num)).1]
    norm_num
  have hspos : 0 < law.weight {0} := by rw [hsingle]; norm_num
  have hppos : 0 < law.weight {0,1} := by rw [hpair]; norm_num
  obtain ⟨hmeas,o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_exists_positive_tree_return_bound ends hends hnoloop W hW 100 hpen law 0 1
      (by decide) hspos hppos hambient 7
  have hco : C o ≤ 4 := by have h := hmin y hconnY; change C o ≤ C y at h; rwa [hcostY] at h
  have hco0 : 0 ≤ C o := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · have h : 0 ≤ W i := (hW i).le
      change (0 : ℝ) ≤ (W i : ℝ)
      exact_mod_cast h
    · exact le_rfl
  have hbad : C o+7 < C x := by linarith only [hco,hcostx]
  have hwm : wmax = 10 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      fin_cases i <;> norm_num [w,W]
    · have h := hmax (7 : Fin 8)
      norm_num [w,W] at h
      exact h
  obtain ⟨hpath,hmean,hae⟩ := hbounds x htreeX hbad
  let s : ℝ := ((7 : ℕ) : ℝ)+1
  let η := min (min (law.weight {0}) (law.weight {0,1})) (law.weight {0}/s)
  let R := η⁻¹*(1+Real.log ((((Nat.card (Fin 5)-1 : ℕ) : ℝ)*wmax)/s))
  change (∫⁻ p : ℕ → BitString 8, σ p ∂μ) ≤ ENNReal.ofReal R at hmean
  have hR : R = K := by norm_num [R,η,hsingle,hpair,s,hwm,Nat.card_eq_fintype_card,K]
  rw [hR] at hmean
  have hhit : transitionTrajectoryState (path 1) (transitionTrajectoryShift path) 2 ∈ U := by
    simpa [transitionTrajectoryState,transitionTrajectoryShift,path,U] using (show (edgeSubsetGraph ends y).IsTree from by
      apply SimpleGraph.isTree_iff_connected_and_card.mpr
      refine ⟨hconnY,?_⟩
      rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcard_y]
      norm_num)
  have hbefore : ∀ j, j < 2 → transitionTrajectoryState (path 1) (transitionTrajectoryShift path) j ∉ U := by
    intro j hj
    have hc : j = 0 ∨ j = 1 := by omega
    rcases hc with rfl | rfl
    · simpa [transitionTrajectoryState,transitionTrajectoryShift,path,U] using hnotA
    · simpa [transitionTrajectoryState,transitionTrajectoryShift,path,U] using hnotB
  have htau : transitionTrajectoryFirstHittingTime U (path 1) (transitionTrajectoryShift path) = ENNReal.ofReal (2 : ℝ) := by
    rw [transitionTrajectoryFirstHittingTime_eq_transitionTrajectoryHittingTime]
    exact transitionTrajectoryHittingTime_eq_ofReal_natCast_of_first_hit U (path 1) (transitionTrajectoryShift path) 2 hhit hbefore
  have hsigma : σ path = 3 := by
    change (1 : ENNReal)+transitionTrajectoryFirstHittingTime U (path 1) (transitionTrajectoryShift path) = 3
    rw [htau]
    norm_num
  have hlowA : C a ≤ C o+7 := by linarith only [hcostA,hco0]
  have hlowB : C b ≤ C o+7 := by linarith only [hcostB,hco0]
  have htie : C a = C b := by rw [hcostA,hcostB]
  have hgrow : (edgeSubsetGraph ends a).edgeFinset.card < (edgeSubsetGraph ends b).edgeFinset.card := by
    rw [hcard_a,hcard_b]
    norm_num
  exact ⟨o,ho,hco,hbad,hmeas,hmean,hae,hxa,hab,hby,hnotA,hnotB,hlowA,hlowB,htie,hgrow,hsigma,(hpath path).2⟩

-- A source-valid active TREE does not supply H's startup margin at qpair.
-- This refutes a proof-method extension,not an algorithmic runtime bound.
example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(0,2),(0,3),(1,3)]
    let W : Fin 6 → ℤ := ![1000,1000,1000,1,1,1]
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let x : BitString 6 := fun i => decide (i.val < 3)
    let independent := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let shifted := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
    Function.Injective (fun i => s((ends i).1,(ends i).2)) ∧
      (∀ i, (ends i).1 ≠ (ends i).2) ∧ (∀ i, 0 < W i) ∧
      (∑ i, w i) < 10000 ∧ (edgeSubsetGraph ends x).IsTree ∧
      C x = 3000 ∧ (∀ i, w i ≤ 1000) ∧ w 0 = 1000 ∧
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧
        (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
        C o ≤ 3 ∧ C o+2996 < C x ∧
        independent.weight {0,1} = (625 : ℝ)/46656 ∧
        shifted.weight {0,1} = (625 : ℝ)/17496 ∧
        1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*1000)/2997) <
          1+independent.weight {0,1} ∧
        1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*1000)/2997) <
          1+shifted.weight {0,1} := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(0,2),(0,3),(1,3)]
  let W : Fin 6 → ℤ := ![1000,1000,1000,1,1,1]
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let x : BitString 6 := fun i => decide (i.val < 3)
  let y : BitString 6 := fun i => decide (3 ≤ i.val)
  let independent := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let shifted := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hW : ∀ i, 0 < W i := by intro i; fin_cases i <;> norm_num [W]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w,W]
  have hpen : (∑ i, w i) < (10000 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 3000 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 3 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  have hmax : ∀ i, w i ≤ 1000 := by intro i; fin_cases i <;> norm_num [w,W]
  have hatt : w 0 = 1000 := by norm_num [w,W]
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hx01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
  have hx12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 1 (by decide)
  have hx23 : (edgeSubsetGraph ends x).Adj 2 3 := hadj x 2 (by decide)
  have hconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hx01.reachable
    · exact hx01.reachable.trans hx12.reachable
    · exact (hx01.reachable.trans hx12.reachable).trans hx23.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ] <;> decide
  have hcard : (edgeSubsetGraph ends x).edgeFinset.card = 3 := by rw [hedges]; decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcard]
    norm_num
  have hy02 : (edgeSubsetGraph ends y).Adj 0 2 := hadj y 3 (by decide)
  have hy03 : (edgeSubsetGraph ends y).Adj 0 3 := hadj y 4 (by decide)
  have hy13 : (edgeSubsetGraph ends y).Adj 1 3 := hadj y 5 (by decide)
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy03.reachable.trans hy13.symm.reachable
    · exact hy02.reachable
    · exact hy03.reachable
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hconn.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  obtain ⟨o,ho,hmin⟩ := edgeSubset_exists_minimum_connected_tree ends w hw hambient
  have hco : C o ≤ 3 := by have h := hmin y hconny; change C o ≤ C y at h; rwa [hcy] at h
  have hbad : C o+2996 < C x := by linarith only [hco,hcx]
  have hqi : independent.weight {0,1} = (625 : ℝ)/46656 := by
    norm_num [independent,independentBitLaw,mutationMaskWeight]
  have hqz : shifted.weight {0,1} = (625 : ℝ)/17496 := by
    rw [(zeroToTwoBitLaw_mask_probabilities (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)).1]
    norm_num
  have hlog : Real.log ((3000 : ℝ)/2997) ≤ (1 : ℝ)/999 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3000 : ℝ)/2997)
    norm_num at h ⊢
    exact h
  have hi : 1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*1000)/2997) <
      1+independent.weight {0,1} := by
    rw [hqi]
    norm_num [Nat.card_eq_fintype_card]
    linarith only [hlog]
  have hz : 1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*1000)/2997) <
      1+shifted.weight {0,1} := by
    rw [hqz]
    norm_num [Nat.card_eq_fintype_card]
    linarith only [hlog]
  exact ⟨hends,hnoloop,hW,hpen,htree,hcx,hmax,hatt,o,ho,hmin,hco,hbad,hqi,hqz,hi,hz⟩


/-- info: @edgeSubset_exists_zeroToTwo_tree_operator_surplus : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
                (edgeSubsetGraph ends fun x => true).Connected →
                  have w := fun i => ↑(W i);
                  have C := fun z => ∑ i, if z i = true then w i else 0;
                  have fit := edgeSubsetFitness ends w penalty;
                  have L := independentBitLaw p hp0 hp1;
                  have Z := zeroToTwoBitLaw hm p hp0 hp1;
                  have qi := p ^ 2 * (1 - p) ^ (m - 2);
                  have qz := qi + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                  ∃ o,
                    (edgeSubsetGraph ends o).IsTree ∧
                      (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                        ∀ (k : ℕ) (x : BitString m),
                          (edgeSubsetGraph ends x).IsTree →
                            C o + ↑k < C x →
                              ∀ (U : BitString m → ℝ),
                                (∀ (z : BitString m),
                                    (edgeSubsetGraph ends z).IsTree →
                                      U z = if C z ≤ C o + ↑k then 0 else 1 + Real.log ((C z - C o) / (↑k + 1))) →
                                  driftAt (L.transition fit) U x - qi ≤ driftAt (Z.transition fit) U x - qz -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_zeroToTwo_tree_operator_surplus

-- Actual bad-tree operator comparison for ALL interior and endpoint bit rates,
-- two active thresholds,and arbitrary real off-TREE continuation values.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
    let W : Fin 3 → ℤ := ![1,3,1]
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => decide (i.val < 2)
    ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧ C o+1 < C x ∧
        ∀ (k : ℕ), k ≤ 1 → ∀ c : ℝ,
          let U := fun z : BitString 3 => if (edgeSubsetGraph ends z).IsTree then
            (if C z ≤ C o+k then 0 else 1+Real.log ((C z-C o)/((k : ℝ)+1))) else c
          let fit := edgeSubsetFitness ends w 100
          let L := independentBitLaw (n := 3) p hp0 hp1
          let Z := zeroToTwoBitLaw (m := 3) (by decide) p hp0 hp1
          driftAt (L.transition fit) U x-p^2*(1-p)^(3-2) ≤
            driftAt (Z.transition fit) U x-(p^2*(1-p)^(3-2)+(1-p)^3*(2/((3 : ℝ)*(3-1)))) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
  let W : Fin 3 → ℤ := ![1,3,1]
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => decide (i.val < 2)
  let y : BitString 3 := fun i => decide (i.val = 0 ∨ i.val = 2)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hW : ∀ i, 0 < W i := by intro i; fin_cases i <;> norm_num [W]
  have hpen : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 4 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  have hstar : edgeSubsetGraph ends x = SimpleGraph.starGraph (0 : Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.starGraph_adj,Fin.exists_fin_succ] <;> decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    rw [hstar]
    exact SimpleGraph.isTree_starGraph (0 : Fin 3)
  have hy01 : (edgeSubsetGraph ends y).Adj 0 1 := ⟨⟨0,by decide,rfl⟩,by decide⟩
  have hy12 : (edgeSubsetGraph ends y).Adj 1 2 := ⟨⟨2,by decide,rfl⟩,by decide⟩
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy01.reachable
    · exact hy01.reachable.trans hy12.reachable
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply hx.connected.mono
    intro u v huv
    rcases huv with ⟨⟨i,_hi,he⟩,hne⟩
    exact ⟨⟨i,rfl,he⟩,hne⟩
  dsimp only
  intro p hp0 hp1
  obtain ⟨o,ho,hmin,hbound⟩ := edgeSubset_exists_zeroToTwo_tree_operator_surplus
    ends hends hnoloop W hW 100 hpen (by decide) p hp0 hp1 hambient
  have hco : C o ≤ 2 := by have h := hmin y hconny; change C o ≤ C y at h; rwa [hcy] at h
  have hbad : C o+1 < C x := by linarith only [hco,hcx]
  refine ⟨o,ho,hco,hbad,?_⟩
  intro k hk c
  have hbadk : C o+k < C x := by
    have hkr : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith only [hbad,hkr]
  apply hbound k x hx hbadk
  intro z hz
  change (if (edgeSubsetGraph ends z).IsTree then
    (if C z ≤ C o+k then 0 else 1+Real.log ((C z-C o)/((k : ℝ)+1))) else c) =
    (if C z ≤ C o+k then 0 else 1+Real.log ((C z-C o)/((k : ℝ)+1)))
  exact if_pos hz


/-- info: @edgeSubset_cyclic_selected_contains_improving_pair : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (w : Fin m → ℝ),
        (∀ (i : Fin m), 0 < w i) →
          ∀ (penalty : ℝ),
            ∑ i, w i < penalty →
              ∀ (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  ∀ (M : MutationMask m),
                    ¬(edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)).IsAcyclic →
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      ∃ i j,
                        i ≠ j ∧
                          {i, j} ⊆ M ∧
                            x i = true ∧
                              x j = false ∧
                                w j < w i ∧
                                  (edgeSubsetGraph ends (mutateWithMask x {i, j})).IsTree ∧
                                    C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i, j}) < C x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_cyclic_selected_contains_improving_pair

-- Positive-radius3 COST-TIE cyclic entrance from a genuine TREE. The returned
-- strictly improving pair must be contained in the SAME causing mask.
example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    let w : Fin 6 → ℝ := ![1,1,1,1,2,2]
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let x : BitString 6 := fun i => decide (i.val = 1 ∨ i.val = 3 ∨ i.val = 4)
    let y : BitString 6 := fun i => decide (i.val < 4)
    let M : MutationMask 6 := {0,2,4}
    let fit := edgeSubsetFitness ends w 10
    let L := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
    (edgeSubsetGraph ends x).IsTree ∧ ¬ (edgeSubsetGraph ends y).IsAcyclic ∧
      C x = C y ∧ selectedAfterMask fit x M = y ∧
      L.weight M = (125 : ℝ)/46656 ∧ Z.weight M = (125 : ℝ)/46656 ∧
      ∃ i j : Fin 6, i ≠ j ∧ ({i,j} : MutationMask 6) ⊆ M ∧
        x i = true ∧ x j = false ∧ w j < w i ∧
        (edgeSubsetGraph ends (mutateWithMask x {i,j})).IsTree ∧
        C (selectedAfterMask fit x {i,j}) < C x := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
  let w : Fin 6 → ℝ := ![1,1,1,1,2,2]
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let x : BitString 6 := fun i => decide (i.val = 1 ∨ i.val = 3 ∨ i.val = 4)
  let y : BitString 6 := fun i => decide (i.val < 4)
  let M : MutationMask 6 := {0,2,4}
  let fit := edgeSubsetFitness ends w 10
  let L := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let Z := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hpen : (∑ i, w i) < (10 : ℝ) := by norm_num [w,Fin.sum_univ_succ]
  have hcx : C x = 4 := by norm_num [C,x,w,Fin.sum_univ_succ]
  have hcy : C y = 4 := by norm_num [C,y,w,Fin.sum_univ_succ]
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hx12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 1 (by decide)
  have hx30 : (edgeSubsetGraph ends x).Adj 3 0 := hadj x 3 (by decide)
  have hx02 : (edgeSubsetGraph ends x).Adj 0 2 := hadj x 4 (by decide)
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hx02.reachable.trans hx12.symm.reachable
    · exact hx02.reachable
    · exact hx30.symm.reachable
  have hfinx : (edgeSubsetGraph ends x).edgeFinset =
      {s((1 : Fin 4),2),s((3 : Fin 4),0),s((0 : Fin 4),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ] <;> decide
  have hcardx : (edgeSubsetGraph ends x).edgeFinset.card = 3 := by rw [hfinx]; decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcardx]
    norm_num
  have hy01 : (edgeSubsetGraph ends y).Adj 0 1 := hadj y 0 (by decide)
  have hy12 : (edgeSubsetGraph ends y).Adj 1 2 := hadj y 1 (by decide)
  have hy23 : (edgeSubsetGraph ends y).Adj 2 3 := hadj y 2 (by decide)
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact hy01.reachable
    · exact hy01.reachable.trans hy12.reachable
    · exact (hy01.reachable.trans hy12.reachable).trans hy23.reachable
  have hfiny : (edgeSubsetGraph ends y).edgeFinset =
      {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3),s((3 : Fin 4),0)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,y,Fin.exists_fin_succ] <;> decide
  have hcardy : (edgeSubsetGraph ends y).edgeFinset.card = 4 := by rw [hfiny]; decide
  have hcycle : ¬ (edgeSubsetGraph ends y).IsAcyclic := by
    intro ha
    have ht : (edgeSubsetGraph ends y).IsTree := ⟨hconny,ha⟩
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hcardy] at hc
    norm_num at hc
  have hcomp (z : BitString 6) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI : Nonempty (Fin 4) := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have hm : mutateWithMask x M = y := by funext i; fin_cases i <;> decide
  have ha : Accepts fit x y := by
    change edgeSubsetFitness ends w 10 x ≤ edgeSubsetFitness ends w 10 y
    dsimp only [edgeSubsetFitness]
    rw [hcomp x hconnx,hcomp y hconny]
    simp only [Nat.cast_one,mul_one]
    change -(10+C x) ≤ -(10+C y)
    rw [hcx,hcy]
  have hsel : selectedAfterMask fit x M = y := by
    change elitistSelect fit x (mutateWithMask x M) = y
    rw [hm]
    exact elitistSelect_of_accepts fit x y ha
  have hM : M.card = 3 := by decide
  have hL : L.weight M = (125 : ℝ)/46656 := by
    norm_num [L,independentBitLaw,mutationMaskWeight,hM]
  have hZ : Z.weight M = (125 : ℝ)/46656 := by
    rw [(zeroToTwoBitLaw_mask_probabilities (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)).1]
    norm_num [hM]
  change (edgeSubsetGraph ends x).IsTree ∧ ¬ (edgeSubsetGraph ends y).IsAcyclic ∧
    C x = C y ∧ selectedAfterMask fit x M = y ∧
    L.weight M = (125 : ℝ)/46656 ∧ Z.weight M = (125 : ℝ)/46656 ∧ _
  refine ⟨hx,hcycle,by rw [hcx,hcy],hsel,hL,hZ,?_⟩
  exact edgeSubset_cyclic_selected_contains_improving_pair ends hends hnoloop w hw
    10 hpen x hx M (by rw [hsel]; exact hcycle)


/-- info: @edgeSubset_connected_weight_drift_ge_deletable_surplus : ∀ {V : Type u_1} [inst : Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (x o : BitString m),
        (edgeSubsetGraph ends x).Connected →
          (edgeSubsetGraph ends o).Connected →
            ∀ (w : Fin m → ℝ),
              (∀ (i : Fin m), 0 < w i) →
                ∀ (penalty : ℝ),
                  ∑ i, w i < penalty →
                    ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                      i ≠ j →
                        law.weight {i, j} ≤ law.weight {i} →
                          have C := fun z => ∑ k, if z k = true then w k else 0;
                          have B := ∑ k with x k = true ∧ (edgeSubsetGraph ends (mutateWithMask x {k})).Connected, w k;
                          law.weight {i, j} * (C x - C o) + (law.weight {i} - law.weight {i, j}) * B ≤
                            C x - expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_connected_weight_drift_ge_deletable_surplus


/-- info: @edgeSubset_cyclic_integer_weight_drift_ge_three_singletons : ∀ {V : Type u_1} [Finite V] {m : ℕ} (ends : Fin m → V × V)
  (W : Fin m → ℤ),
  (∀ (i : Fin m), 0 < W i) →
    ∀ (penalty : ℝ),
      ∑ i, ↑(W i) < penalty →
        ∀ (law : StaticUnaryUnbiasedMutation m) (i : Fin m) (x : BitString m),
          (edgeSubsetGraph ends x).Connected →
            ¬(edgeSubsetGraph ends x).IsAcyclic →
              have w := fun k => ↑(W k);
              have C := fun z => ∑ k, if z k = true then w k else 0;
              3 * law.weight {i} ≤ C x - expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_three_singletons

-- Concrete actual zero-to-two triangle ROW;not an initial-TREE reachability claim.
-- All three cycle-edge singleton masks have positive exact mass4/27.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let C := fun z : BitString 3 => ∑ i, if z i then (1 : ℝ) else 0
    let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
    (4 : ℝ)/9 ≤ C (fun _ => true)-
      expectedValueAfter (law.transition (edgeSubsetFitness ends (fun _ => 1) 100)) C (fun _ => true) := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let x : BitString 3 := fun _ => true
  let W : Fin 3 → ℤ := fun _ => 1
  let law := zeroToTwoBitLaw (m := 3) (by decide) (1/3 : ℝ) (by norm_num) (by norm_num)
  have htop : edgeSubsetGraph ends x = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hgraph : edgeSubsetGraph ends x = SimpleGraph.cycleGraph 3 := by
    rw [htop,SimpleGraph.cycleGraph_three_eq_top]
  have hconn : (edgeSubsetGraph ends x).Connected := by
    rw [hgraph]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    rw [hgraph]
    intro h
    exact h (SimpleGraph.cycleGraph.cycle 0) (SimpleGraph.cycleGraph.isCycle_cycle (n := 0))
  have h := edgeSubset_cyclic_integer_weight_drift_ge_three_singletons ends W
    (by intro i; norm_num [W]) 100 (by norm_num [W,Fin.sum_univ_succ]) law 0 x hconn hcycle
  have hmass : law.weight {0} = (4 : ℝ)/27 := by
    have hweights := (zeroToTwoBitLaw_mask_probabilities (m := 3) (by decide) (1/3 : ℝ)
      (by norm_num) (by norm_num)).1
    norm_num [law,hweights]
  have hcoeff : (3 : ℝ)*((4 : ℝ)/27) = (4 : ℝ)/9 := by norm_num
  rw [hmass,hcoeff] at h
  change (4 : ℝ)/9 ≤ (∑ k, if x k then (1 : ℝ) else 0)-
    expectedValueAfter (law.transition (edgeSubsetFitness ends (fun _ => 1) 100))
      (fun z => ∑ k, if z k then (1 : ℝ) else 0) x
  simpa only [W,Int.cast_one] using h



/-- info: @edgeSubset_integer_three_singleton_threshold_query_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                i ≠ j →
                  0 < law.weight {i} →
                    0 < law.weight {i, j} →
                      (edgeSubsetGraph ends fun x => true).Connected →
                        ∀ (k : ℕ),
                          have w := fun i => ↑(W i);
                          have C := fun z => ∑ i, if z i = true then w i else 0;
                          have P := law.transition (edgeSubsetFitness ends w penalty);
                          let J := edgeSubset_queryTransition ends w penalty law;
                          have s := ↑k + 1;
                          have η := min (min (law.weight {i}) (law.weight {i, j})) (3 * law.weight {i} / s);
                          ∃ o,
                            (edgeSubsetGraph ends o).IsTree ∧
                              (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                ∃ wmax,
                                  (∃ i, w i = wmax) ∧
                                    (∀ (i : Fin m), w i ≤ wmax) ∧
                                      ∀ (x : BitString m),
                                        (edgeSubsetGraph ends x).IsTree →
                                          have R :=
                                            if C x ≤ C o + ↑k then 0
                                            else η⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / s));
                                          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                              ENNReal.ofReal R ∧
                                            runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                  (x, x) ≤
                                                ENNReal.ofReal R ∧
                                              ∫⁻ (path : ℕ → BitString m × BitString m),
                                                  transitionTrajectoryFirstHittingTime
                                                      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                      path +
                                                    1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                                ENNReal.ofReal R + 1 -/
#guard_msgs in
#check @ECRuntime.edgeSubset_integer_three_singleton_threshold_query_runtime_bound

-- SAME actual heavy triangle:stronger eta3 halves the active k3 coefficient.
-- Calibrated k1 and already-hit k100 preserve their actual clock semantics.
example :
    let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
    let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
    let x : BitString 3 := fun i => if i.val = 1 then false else true
    let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 3) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 3 × BitString 3),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
      else if k = 3 then (27/2 : ℝ)*(1+Real.log (5/2)) else 0
    ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
      ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k)+1 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 3 → Fin 3 × Fin 3 := fun i => (i,i+1)
  let W : Fin 3 → ℤ := fun i => if i.val = 2 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 3 => ∑ i, if z i then w i else 0
  let x : BitString 3 := fun i => if i.val = 1 then false else true
  let y : BitString 3 := fun i => if i.val = 2 then false else true
  let law := independentBitLaw (n := 3) (1/3 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 3) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => if k = 1 then (27/2 : ℝ)*(1+Real.log 5)
    else if k = 3 then (27/2 : ℝ)*(1+Real.log (5/2)) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [ends]
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by
    intro i
    fin_cases i <;> decide
  have htop : edgeSubsetGraph ends (fun _ => true) = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,SimpleGraph.fromEdgeSet_adj,Fin.exists_fin_succ] <;> decide
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    rw [htop,← SimpleGraph.cycleGraph_three_eq_top]
    exact SimpleGraph.cycleGraph_connected (n := 2)
  have h01x : (edgeSubsetGraph ends x).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
  have h02x : (edgeSubsetGraph ends x).Adj 0 2 := by
    norm_num [edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    decide
  have hconnx : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01x.reachable
    · exact h02x.reachable
  have h01y : (edgeSubsetGraph ends y).Adj 0 1 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
  have h12y : (edgeSubsetGraph ends y).Adj 1 2 := by
    norm_num [edgeSubsetGraph,ends,y,Fin.exists_fin_succ]
    decide
  have hconny : (edgeSubsetGraph ends y).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01y.reachable
    · exact h01y.reachable.trans h12y.reachable
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 3),1),s((0 : Fin 3),2)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 3),1),s((0 : Fin 3),2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcx : C x = 6 := by norm_num [C,x,w,W,Fin.sum_univ_succ]
  have hcy : C y = 2 := by norm_num [C,y,w,W,Fin.sum_univ_succ]
  have hsingle : law.weight {0} = (4 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {0,1} = (2 : ℝ)/27 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hspos : 0 < law.weight {0} := by rw [hsingle]; norm_num
  have hppos : 0 < law.weight {0,1} := by rw [hpair]; norm_num
  change ∀ k : ℕ, k = 1 ∨ k = 3 ∨ k = 100 →
    ∃ o : BitString 3, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 2 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k)+1 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_three_singleton_threshold_query_runtime_bound ends hends hnoloop W hw
      100 hp law 0 1 (by decide) hspos hppos hambient k
  have hco : C o ≤ 2 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hcononneg : 0 ≤ C o := by
    dsimp only [C]
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : o i = true
    · simp only [hz,if_true]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · simp [hz]
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (2 : Fin 3)
      norm_num [w,W] at h
      exact h
  let η := fun k : ℕ => min (min (law.weight {0}) (law.weight {0,1})) ((3*law.weight {0})/((k : ℝ)+1))
  let R := fun start : BitString 3 => if C start ≤ C o+k then 0 else
    (η k)⁻¹*(1+Real.log ((((Nat.card (Fin 3)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ ENNReal.ofReal (R x)+1 at he
  have hRx : R x = K k := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_one,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hn : ¬ C x ≤ C o+(3 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_pos hh]
      norm_num [K]
  rw [hRx] at hs hr he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 3 × BitString 3) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 3 × BitString 3)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 3 × BitString 3),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he,hos0,hor0,he1⟩





/-- info: @edgeSubset_integer_three_singleton_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (law : StaticUnaryUnbiasedMutation m),
                6 ≤ m →
                  ∀ (i j : Fin m),
                    i ≠ j →
                      0 < law.weight {i} →
                        0 < law.weight {i, j} →
                          (edgeSubsetGraph ends fun x => true).Connected →
                            ∀ (k : ℕ),
                              have w := fun i => ↑(W i);
                              have C := fun z => ∑ i, if z i = true then w i else 0;
                              have P := law.transition (edgeSubsetFitness ends w penalty);
                              let J := edgeSubset_queryTransition ends w penalty law;
                              have s := ↑k + 1;
                              have η := min (min (law.weight {i}) (law.weight {i, j})) (3 * law.weight {i} / s);
                              ∃ o,
                                (edgeSubsetGraph ends o).IsTree ∧
                                  (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                    ∃ wmax,
                                      (∃ i, w i = wmax) ∧
                                        (∀ (i : Fin m), w i ≤ wmax) ∧
                                          ∀ (x : BitString m),
                                            (edgeSubsetGraph ends x).IsTree →
                                              have R :=
                                                if C x ≤ C o + ↑k then 0
                                                else η⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / s));
                                              runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                                  ENNReal.ofReal R ∧
                                                runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                      (x, x) ≤
                                                    ENNReal.ofReal R ∧
                                                  ∫⁻ (path : ℕ → BitString m × BitString m),
                                                      transitionTrajectoryFirstHittingTime
                                                          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                          (x, x) path +
                                                        1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                                    if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_integer_three_singleton_threshold_physical_runtime_bound

-- Actual six-edge K4: active thresholds1/10;already-hit100;physical startup absorbed.
example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let x : BitString 6 := fun i => decide (i.val < 3)
    let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 6) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => if k = 1 then (46656/625 : ℝ)*(1+Real.log (15/2))
      else if k = 10 then (46656/625 : ℝ)*(1+Real.log (15/11)) else 0
    ∀ k : ℕ, k = 1 ∨ k = 10 ∨ k = 100 →
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ (if k = 100 then 1 else ENNReal.ofReal (K k)) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
  let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let x : BitString 6 := fun i => decide (i.val < 3)
  let y : BitString 6 := fun i => decide (3 ≤ i.val)
  let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 6) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => if k = 1 then (46656/625 : ℝ)*(1+Real.log (15/2))
    else if k = 10 then (46656/625 : ℝ)*(1+Real.log (15/11)) else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 6)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 3 = true ∧ z 4 = true ∧ z 5 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨h3,h4,h5⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 h3
      have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 4 h4
      have h13 : (edgeSubsetGraph ends z).Adj 1 3 := hadj z 5 h5
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h30.symm.reachable.trans h13.symm.reachable
      · exact h02.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val)).card = 3 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 3 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hsingle : law.weight {0} = (3125 : ℝ)/46656 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {0,1} = (625 : ℝ)/46656 := by norm_num [law,independentBitLaw,mutationMaskWeight]
  have hspos : 0 < law.weight {0} := by rw [hsingle]; norm_num
  have hppos : 0 < law.weight {0,1} := by rw [hpair]; norm_num
  change ∀ k : ℕ, k = 1 ∨ k = 10 ∨ k = 100 →
    ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ (if k = 100 then 1 else ENNReal.ofReal (K k)) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_three_singleton_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp law (by decide) 0 1 (by decide) hspos hppos hambient k
  have hco : C o ≤ 3 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hcononneg : 0 ≤ C o := by
    dsimp only [C]
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : o i = true
    · simp only [hz,if_true]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · simp [hz]
  have hgap : (12 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  let η := fun k : ℕ => min (min (law.weight {0}) (law.weight {0,1})) ((3*law.weight {0})/((k : ℝ)+1))
  let R := fun start : BitString 6 => if C start ≤ C o+k then 0 else
    (η k)⁻¹*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hRx : R x = K k := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_one,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hn : ¬ C x ≤ C o+(10 : ℝ) := by linarith only [hgap]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_neg hn]
      norm_num [K,η,hsingle,hpair,hwm,Nat.card_eq_fintype_card]
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      dsimp only [R]
      simp only [Nat.cast_ofNat,if_pos hh]
      norm_num [K]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ if k = 100 then 1 else ENNReal.ofReal (K k) := by
    rcases hk with rfl | rfl | rfl
    · have hn : ¬ C x ≤ C o+(1 : ℝ) := by linarith only [hgap]
      simpa only [Nat.cast_one,if_neg hn,show ¬ (1 : ℕ) = 100 by decide,if_false] using he
    · have hn : ¬ C x ≤ C o+(10 : ℝ) := by linarith only [hgap]
      simpa only [Nat.cast_ofNat,if_neg hn,show ¬ (10 : ℕ) = 100 by decide,if_false] using he
    · have hh : C x ≤ C o+(100 : ℝ) := by linarith only [hcx,hcononneg]
      simpa only [Nat.cast_ofNat,if_pos hh,if_pos rfl,if_true] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 6 × BitString 6) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 6 × BitString 6)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩





/-- info: @edgeSubset_independent_three_singleton_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 6 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    k + 1 ≤ 3 * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := independentBitLaw p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else
                                          ↑m ^ 2 / (1 - p) ^ (m - 2) *
                                            (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_three_singleton_threshold_physical_runtime_bound


/-- info: @edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 6 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    (k + 1) * (3 * m - 2) ≤ 3 * m * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound

-- Actual named independent law;expanded active threshold10;original clocks and optimizer0/0/1.
example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let x : BitString 6 := fun i => decide (i.val < 3)
    let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 6) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (46656/625 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 10 →
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
  let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let x : BitString 6 := fun i => decide (i.val < 3)
  let y : BitString 6 := fun i => decide (3 ≤ i.val)
  let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 6) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (46656/625 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 6)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 3 = true ∧ z 4 = true ∧ z 5 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨h3,h4,h5⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 h3
      have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 4 h4
      have h13 : (edgeSubsetGraph ends z).Adj 1 3 := hadj z 5 h5
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h30.symm.reachable.trans h13.symm.reachable
      · exact h02.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val)).card = 3 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 3 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  change ∀ k : ℕ, k = 1 ∨ k = 10 →
    ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : k+1 ≤ 3*(6-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_three_singleton_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 3 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (12 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((6 : ℝ)^2/(1-(1/6 : ℝ))^4)
  let R := fun start : BitString 6 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 6 × BitString 6) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 6 × BitString 6)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩





-- Actual named zeroToTwo law;expanded active threshold4;original clocks and optimizer0/0/1.
example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let x : BitString 6 := fun i => decide (i.val < 3)
    let law := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 6) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (17496/625 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 4 →
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
  let W : Fin 6 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  let x : BitString 6 := fun i => decide (i.val < 3)
  let y : BitString 6 := fun i => decide (3 ≤ i.val)
  let law := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 6) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (17496/625 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 6)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 3 = true ∧ z 4 = true ∧ z 5 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨h3,h4,h5⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 h3
      have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 4 h4
      have h13 : (edgeSubsetGraph ends z).Adj 1 3 := hadj z 5 h5
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h30.symm.reachable.trans h13.symm.reachable
      · exact h02.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 6 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val)).card = 3 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 3 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  change ∀ k : ℕ, k = 1 ∨ k = 4 →
    ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 3 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : (k+1)*(3*6-2) ≤ 3*6*(6-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 3 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (12 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 6)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((1/6 : ℝ)^2*(1-1/6 : ℝ)^4+(1-1/6 : ℝ)^6*(2/((6 : ℝ)*(6-1))))⁻¹
  let R := fun start : BitString 6 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 6 × BitString 6) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 6 × BitString 6)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 6 × BitString 6),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩





/-- info: @edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 4 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    k + 1 ≤ 3 * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := independentBitLaw p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else
                                          ↑m ^ 2 / (1 - p) ^ (m - 2) *
                                            (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound


/-- info: @edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ}
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              ∀ (hm : 4 ≤ m),
                (edgeSubsetGraph ends fun x => true).Connected →
                  ∀ (k : ℕ),
                    (k + 1) * (3 * m - 2) ≤ 3 * m * (m - 1) →
                      have w := fun i => ↑(W i);
                      have C := fun z => ∑ i, if z i = true then w i else 0;
                      let p := 1 / ↑m;
                      have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
                      have P := law.transition (edgeSubsetFitness ends w penalty);
                      let J := edgeSubset_queryTransition ends w penalty law;
                      have q := p ^ 2 * (1 - p) ^ (m - 2) + (1 - p) ^ m * (2 / (↑m * (↑m - 1)));
                      ∃ o,
                        (edgeSubsetGraph ends o).IsTree ∧
                          (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                            ∃ wmax,
                              (∃ i, w i = wmax) ∧
                                (∀ (i : Fin m), w i ≤ wmax) ∧
                                  ∀ (x : BitString m),
                                    (edgeSubsetGraph ends x).IsTree →
                                      have R :=
                                        if C x ≤ C o + ↑k then 0
                                        else q⁻¹ * (1 + Real.log (↑(Nat.card V - 1) * wmax / (↑k + 1)));
                                      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                          ENNReal.ofReal R ∧
                                        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x) ≤
                                            ENNReal.ofReal R ∧
                                          ∫⁻ (path : ℕ → BitString m × BitString m),
                                              transitionTrajectoryFirstHittingTime
                                                  {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                  path +
                                                1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                            if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound

-- Actual independent m4,activek3 outside OLD calibration;optimizer0/0/1.
example :
    let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
    let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
    let x : BitString 4 := fun i => decide (i.val < 3)
    let law := independentBitLaw (n := 4) (1/4 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 4) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 4 × BitString 4),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (256/9 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 3 →
      ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
  let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
  let x : BitString 4 := fun i => decide (i.val < 3)
  let y : BitString 4 := fun i => decide (1 ≤ i.val)
  let law := independentBitLaw (n := 4) (1/4 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 4) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 4 × BitString 4),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (256/9 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 4) (i : Fin 4) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 4)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 1 = true ∧ z 2 = true ∧ z 3 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨ha,hb,hc⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 ha
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 hb
      have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 hc
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact (h30.symm.reachable.trans h23.symm.reachable).trans h12.symm.reachable
      · exact h30.symm.reachable.trans h23.symm.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 4 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 4 => 3 ≤ i.val)).card = 1 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 11 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  change ∀ k : ℕ, k = 1 ∨ k = 3 →
    ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : k+1 ≤ 3*(4-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 11 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 4)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((4 : ℝ)^2/(1-(1/4 : ℝ))^2)
  let R := fun start : BitString 4 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 4 × BitString 4) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 4 × BitString 4)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 4 × BitString 4),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩







-- Actual independent m5,activek7 outside OLD calibration;optimizer0/0/1.
example :
    let ends : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2)]
    let W : Fin 5 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 5 => ∑ i, if z i then w i else 0
    let x : BitString 5 := fun i => decide (i.val < 3)
    let law := independentBitLaw (n := 5) (1/5 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 5) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 5 × BitString 5),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (3125/64 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 7 →
      ∃ o : BitString 5, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 7 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2)]
  let W : Fin 5 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 5 => ∑ i, if z i then w i else 0
  let x : BitString 5 := fun i => decide (i.val < 3)
  let y : BitString 5 := fun i => decide (i.val = 0 ∨ 3 ≤ i.val)
  let law := independentBitLaw (n := 5) (1/5 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 5) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 5 × BitString 5),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (3125/64 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 5) (i : Fin 5) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 5)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 0 = true ∧ z 3 = true ∧ z 4 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨ha,hb,hc⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 ha
      have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 hb
      have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 4 hc
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 5 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 5 => 3 ≤ i.val)).card = 2 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 7 := by
    norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
    norm_num [Fin.ext_iff]
  change ∀ k : ℕ, k = 1 ∨ k = 7 →
    ∃ o : BitString 5, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 7 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : k+1 ≤ 3*(5-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 7 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (8 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 5)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((5 : ℝ)^2/(1-(1/5 : ℝ))^3)
  let R := fun start : BitString 5 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 5 × BitString 5) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 5 × BitString 5)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 5 × BitString 5),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩







-- Actual zeroToTwo m4,activek2 outside OLD calibration;optimizer0/0/1.
example :
    let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
    let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
    let x : BitString 4 := fun i => decide (i.val < 3)
    let law := zeroToTwoBitLaw (m := 4) (by decide) (1/4 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 4) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 4 × BitString 4),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (512/45 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 2 →
      ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
  let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
  let x : BitString 4 := fun i => decide (i.val < 3)
  let y : BitString 4 := fun i => decide (1 ≤ i.val)
  let law := zeroToTwoBitLaw (m := 4) (by decide) (1/4 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 4) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 4 × BitString 4),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (512/45 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 4) (i : Fin 4) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 4)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 1 = true ∧ z 2 = true ∧ z 3 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨ha,hb,hc⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 ha
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 hb
      have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 hc
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact (h30.symm.reachable.trans h23.symm.reachable).trans h12.symm.reachable
      · exact h30.symm.reachable.trans h23.symm.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 4 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 4 => 3 ≤ i.val)).card = 1 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 11 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  change ∀ k : ℕ, k = 1 ∨ k = 2 →
    ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : (k+1)*(3*4-2) ≤ 3*4*(4-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 11 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (4 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 4)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((1/4 : ℝ)^2*(1-1/4 : ℝ)^2+(1-1/4 : ℝ)^4*(2/((4 : ℝ)*(4-1))))⁻¹
  let R := fun start : BitString 4 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 4 × BitString 4) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 4 × BitString 4)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 4 × BitString 4),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩





-- Actual zeroToTwo m5,activek3 outside OLD calibration;optimizer0/0/1.
example :
    let ends : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2)]
    let W : Fin 5 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 5 => ∑ i, if z i then w i else 0
    let x : BitString 5 := fun i => decide (i.val < 3)
    let law := zeroToTwoBitLaw (m := 5) (by decide) (1/5 : ℝ) (by norm_num) (by norm_num)
    let P := law.transition (edgeSubsetFitness ends w 100)
    let J := edgeSubset_queryTransition ends w 100 law
    let E := fun (o start : BitString 5) (k : ℕ) =>
      ∫⁻ path : ℕ → (BitString 5 × BitString 5),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
    let K := fun k : ℕ => (15625/832 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
    ∀ k : ℕ, k = 1 ∨ k = 3 →
      ∃ o : BitString 5, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 7 ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
        E o x k ≤ ENNReal.ofReal (K k) ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧
        E o o k = 1 := by
  classical
  let ends : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0),(0,2)]
  let W : Fin 5 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 5 => ∑ i, if z i then w i else 0
  let x : BitString 5 := fun i => decide (i.val < 3)
  let y : BitString 5 := fun i => decide (i.val = 0 ∨ 3 ≤ i.val)
  let law := zeroToTwoBitLaw (m := 5) (by decide) (1/5 : ℝ) (by norm_num) (by norm_num)
  let P := law.transition (edgeSubsetFitness ends w 100)
  let J := edgeSubset_queryTransition ends w 100 law
  let E := fun (o start : BitString 5) (k : ℕ) =>
    ∫⁻ path : ℕ → (BitString 5 × BitString 5),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (start,start) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (start,start)
  let K := fun k : ℕ => (15625/832 : ℝ)*(1+Real.log (15/((k : ℝ)+1)))
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 5) (i : Fin 5) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 5)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 0 = true ∧ z 3 = true ∧ z 4 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨ha,hb,hc⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 ha
      have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 hb
      have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 4 hc
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 5 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 5 => 3 ≤ i.val)).card = 2 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 7 := by
    norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
    norm_num [Fin.ext_iff]
  change ∀ k : ℕ, k = 1 ∨ k = 3 →
    ∃ o : BitString 5, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 7 ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (K k) ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (K k) ∧
      E o x k ≤ ENNReal.ofReal (K k) ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 ∧ E o o k = 1
  intro k hk
  have hcal : (k+1)*(3*5-2) ≤ 3*5*(5-1) := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      100 hp (by decide) hambient k hcal
  have hco : C o ≤ 7 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hgap : (8 : ℝ) ≤ C x-C o := by linarith only [hcx,hco]
  have hwm : wmax = 5 := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hatt
      rw [← hi]
      dsimp only [w,W]
      split_ifs <;> norm_num
    · have h := hmax (0 : Fin 5)
      norm_num [w,W] at h
      exact h
  let coeff : ℝ := ((1/5 : ℝ)^2*(1-1/5 : ℝ)^3+(1-1/5 : ℝ)^5*(2/((5 : ℝ)*(5-1))))⁻¹
  let R := fun start : BitString 5 => if C start ≤ C o+k then 0 else
    coeff*(1+Real.log ((((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
  obtain ⟨hs,hr,he⟩ := hbounds x htree
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal (R x) at hs
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal (R x) at hr
  change E o x k ≤ if C x ≤ C o+k then 1 else ENNReal.ofReal (R x) at he
  have hn : ¬ C x ≤ C o+(k : ℝ) := by
    rcases hk with rfl | rfl <;> norm_num only [Nat.cast_ofNat,Nat.cast_one] <;> linarith only [hgap]
  have hRx : R x = K k := by
    dsimp only [R]
    rw [if_neg hn]
    norm_num [K,coeff,hwm,Nat.card_eq_fintype_card]
  rw [hRx] at hs hr he
  have he' : E o x k ≤ ENNReal.ofReal (K k) := by
    simpa only [if_neg hn] using he
  obtain ⟨hos,hor,_hoe⟩ := hbounds o ho
  have hop : C o ≤ C o+(k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o ≤ ENNReal.ofReal (R o) at hos
  change runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) ≤ ENNReal.ofReal (R o) at hor
  have hRo : R o = 0 := if_pos hop
  rw [hRo,ENNReal.ofReal_zero] at hos hor
  have hos0 : runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} o = 0 := by
    exact le_antisymm hos bot_le
  have hor0 : runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (o,o) = 0 := by
    exact le_antisymm hor bot_le
  have he1 : E o o k = 1 := by
    let T : Set (BitString 5 × BitString 5) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k}
    have hmem : (o,o) ∈ T := ⟨ho,hop⟩
    have hz (path : ℕ → (BitString 5 × BitString 5)) :
        transitionTrajectoryFirstHittingTime T (o,o) path = 0 := by
      have hex : ∃ n, transitionTrajectoryState (o,o) path n ∈ T := ⟨0,hmem⟩
      rw [transitionTrajectoryFirstHittingTime,dif_pos hex]
      have hf : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hmem)
      rw [hf]
      norm_num
    change (∫⁻ path : ℕ → (BitString 5 × BitString 5),
      transitionTrajectoryFirstHittingTime T (o,o) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 100 law) (o,o)) = 1
    simp_rw [hz,zero_add]
    simp
  exact ⟨o,ho,hco,hs,hr,he',hos0,hor0,he1⟩





/-- info: @edgeSubset_positiveTreeReturnBudget : {V : Type u_1} →
  {m : ℕ} →
    (Fin m → V × V) →
      (Fin m → ℝ) → ℝ → StaticUnaryUnbiasedMutation m → Fin m → Fin m → BitString m → ℝ → ℕ → BitString m → ℝ -/
#guard_msgs in
#check @ECRuntime.edgeSubset_positiveTreeReturnBudget


/-- info: @edgeSubset_exists_attained_tree_return_budget_comparison : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V)
  (W : Fin m → ℤ),
  (∀ (i : Fin m), 0 < W i) →
    (edgeSubsetGraph ends fun x => true).Connected →
      ∀ (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
        have w := fun r => ↑(W r);
        have C := fun z => ∑ r, if z r = true then w r else 0;
        ∃ o,
          (edgeSubsetGraph ends o).IsTree ∧
            (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
              ∀ (k : ℕ) (x : BitString m),
                (edgeSubsetGraph ends x).IsTree →
                  C o + ↑k < C x →
                    ∃ b,
                      k + 1 ≤ b ∧
                        ↑b ≤ C x - C o ∧
                          (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z - C o = ↑b) ∧
                            (∀ (z : BitString m),
                                (edgeSubsetGraph ends z).IsTree → (C z - C o < ↑k + 1 ↔ C z - C o < ↑b)) ∧
                              ∀ (N : ℕ),
                                edgeSubset_positiveTreeReturnBudget ends w penalty law i j o (↑k + 1) N x -
                                    (1 + Real.log ((C x - C o) / (↑k + 1))) ≤
                                  edgeSubset_positiveTreeReturnBudget ends w penalty law i j o (↑b) N x -
                                    (1 + Real.log ((C x - C o) / ↑b)) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_attained_tree_return_budget_comparison

-- Mathematical contract:first positive step,actual kernel,zero payoff if TREE has not returned.
example {V : Type*} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
    (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m)
    (o x : BitString m) (s : ℝ) :
    edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s 0 x =
      law.weight {i,j}+expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty))
        (fun z => if (edgeSubsetGraph ends z).IsTree then
          (if (∑ k, if z k then w k else 0)-(∑ k, if o k then w k else 0) < s
            then 0 else 1+Real.log
              (((∑ k, if z k then w k else 0)-(∑ k, if o k then w k else 0))/s))
          else 0) x := by rfl

-- Mathematical contract:stop at ANY literal TREE;otherwise continue the SAME actual budget.
example {V : Type*} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
    (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m)
    (o x : BitString m) (s : ℝ) (N : ℕ) :
    edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s (N+1) x =
      law.weight {i,j}+expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty))
        (fun z => if (edgeSubsetGraph ends z).IsTree then
          (if (∑ k, if z k then w k else 0)-(∑ k, if o k then w k else 0) < s
            then 0 else 1+Real.log
              (((∑ k, if z k then w k else 0)-(∑ k, if o k then w k else 0))/s))
          else edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N z) x := by rfl

private theorem p07_attained_budget_cycle_fixture (law : StaticUnaryUnbiasedMutation 4) :
    let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
    let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
    let x : BitString 4 := fun i => decide (i.val < 3)
    ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
      ∃ b : ℕ, 2 ≤ b ∧ (b : ℝ) ≤ C x-C o ∧
        (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C o = (b : ℝ)) ∧
        (∀ z, (edgeSubsetGraph ends z).IsTree → (C z-C o < 2 ↔ C z-C o < (b : ℝ))) ∧
        ∀ N : ℕ,
          edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o 2 N x-
            (1+Real.log ((C x-C o)/2)) ≤
          edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o (b : ℝ) N x-
            (1+Real.log ((C x-C o)/(b : ℝ)))
 := by
  classical
  let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
  let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
  let x : BitString 4 := fun i => decide (i.val < 3)
  let y : BitString 4 := fun i => decide (1 ≤ i.val)
  change ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
      ∃ b : ℕ, 2 ≤ b ∧ (b : ℝ) ≤ C x-C o ∧
        (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C o = (b : ℝ)) ∧
        (∀ z, (edgeSubsetGraph ends z).IsTree → (C z-C o < 2 ↔ C z-C o < (b : ℝ))) ∧
        ∀ N : ℕ,
          edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o 2 N x-
            (1+Real.log ((C x-C o)/2)) ≤
          edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o (b : ℝ) N x-
            (1+Real.log ((C x-C o)/(b : ℝ)))

  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by
    decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 4) (i : Fin 4) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hpaths (z : BitString 4)
      (h : (z 0 = true ∧ z 1 = true ∧ z 2 = true) ∨
        (z 1 = true ∧ z 2 = true ∧ z 3 = true)) : (edgeSubsetGraph ends z).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases h with ⟨h0,h1,h2⟩ | ⟨ha,hb,hc⟩
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h0
      have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 h1
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 h2
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 1 ha
      have h23 : (edgeSubsetGraph ends z).Adj 2 3 := hadj z 2 hb
      have h30 : (edgeSubsetGraph ends z).Adj 3 0 := hadj z 3 hc
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact (h30.symm.reachable.trans h23.symm.reachable).trans h12.symm.reachable
      · exact h30.symm.reachable.trans h23.symm.reachable
      · exact h30.symm.reachable
  have hconnx : (edgeSubsetGraph ends x).Connected := hpaths x (Or.inl (by decide))
  have hconny : (edgeSubsetGraph ends y).Connected := hpaths y (Or.inr (by decide))
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := hpaths _ (Or.inl (by decide))
  have hedges : (edgeSubsetGraph ends x).edgeFinset = {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have htree : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconnx,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hedges,hcard]
    norm_num
  have hw : ∀ i, 0 < W i := by intro i; dsimp only [W]; split_ifs <;> norm_num
  have hp : (∑ i, w i) < (100 : ℝ) := by norm_num [w,W,Fin.sum_univ_succ]
  have hcsmall : (Finset.univ.filter (fun i : Fin 4 => i.val < 3)).card = 3 := by decide
  have hclarge : (Finset.univ.filter (fun i : Fin 4 => 3 ≤ i.val)).card = 1 := by decide
  have hcx : C x = 15 := by norm_num [C,x,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  have hcy : C y = 11 := by norm_num [C,y,w,W,Fin.sum_univ_succ,hcsmall,hclarge]
  obtain ⟨o,ho,hmin,hbounds⟩ :=
    edgeSubset_exists_attained_tree_return_budget_comparison ends W hw hambient 100 law 0 1
  have hco : C o ≤ 11 := by
    have h := hmin y hconny
    change C o ≤ C y at h
    rwa [hcy] at h
  have hbad : C o+(1 : ℝ) < C x := by linarith only [hco,hcx]
  obtain ⟨b,hb,hbx,hatt,hcut,hdef⟩ := hbounds 1 x htree (by simpa only [Nat.cast_one] using hbad)
  norm_num only [Nat.cast_one,one_add_one_eq_two] at hcut hdef
  exact ⟨o,ho,hco,b,hb,hbx,hatt,hcut,hdef⟩


-- Both original standard named laws;positive pair mass;active heavy initial TREE.
example :
    let L := independentBitLaw (n := 4) (1/4 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 4) (by decide) (1/4 : ℝ) (by norm_num) (by norm_num)
    let F := fun law : StaticUnaryUnbiasedMutation 4 =>
      let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3),(3,0)]
      let W : Fin 4 → ℤ := fun i => if i.val < 3 then 5 else 1
      let w := fun i => (W i : ℝ)
      let C := fun z : BitString 4 => ∑ i, if z i then w i else 0
      let x : BitString 4 := fun i => decide (i.val < 3)
      ∃ o : BitString 4, (edgeSubsetGraph ends o).IsTree ∧ C o ≤ 11 ∧
        ∃ b : ℕ, 2 ≤ b ∧ (b : ℝ) ≤ C x-C o ∧
          (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C o = (b : ℝ)) ∧
          (∀ z, (edgeSubsetGraph ends z).IsTree → (C z-C o < 2 ↔ C z-C o < (b : ℝ))) ∧
          ∀ N : ℕ,
            edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o 2 N x-
              (1+Real.log ((C x-C o)/2)) ≤
            edgeSubset_positiveTreeReturnBudget ends w 100 law 0 1 o (b : ℝ) N x-
              (1+Real.log ((C x-C o)/(b : ℝ)))
    0 < L.weight {0,1} ∧ 0 < Z.weight {0,1} ∧ F L ∧ F Z := by
  classical
  dsimp only
  refine ⟨?_,?_,p07_attained_budget_cycle_fixture _,p07_attained_budget_cycle_fixture _⟩
  · norm_num [independentBitLaw,mutationMaskWeight,Finset.card_pair (show (0 : Fin 4) ≠ 1 by decide)]
  · rw [(zeroToTwoBitLaw_mask_probabilities (m := 4) (by decide)
      (1/4 : ℝ) (by norm_num) (by norm_num)).1]
    norm_num [Finset.card_pair (show (0 : Fin 4) ≠ 1 by decide)]

/-- info: @edgeSubset_standard_oneHeavy_tree_return_charge : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (hm : 4 ≤ m) (e : Fin m) (H : ℤ),
        ↑m < H →
          (edgeSubsetGraph ends fun k => decide (k ≠ e)).Connected →
            ∀ (penalty : ℝ),
              ∑ k, ↑(if k = e then H else 1) < penalty →
                ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
                  p = 1 / ↑m →
                    ∀ (law : StaticUnaryUnbiasedMutation m),
                      law = independentBitLaw p hp0 hp1 ∨ law = zeroToTwoBitLaw ⋯ p hp0 hp1 →
                        ∀ (i j : Fin m),
                          i ≠ j →
                            have w := fun k => ↑(if k = e then H else 1);
                            have C := fun z => ∑ k, if z k = true then w k else 0;
                            ∃ o,
                              (edgeSubsetGraph ends o).IsTree ∧
                                o e = false ∧
                                  (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                    ∀ (s : ℝ),
                                      0 < s →
                                        s ≤ ↑H - 1 →
                                          ∀ (x : BitString m),
                                            (edgeSubsetGraph ends x).IsTree →
                                              x e = true →
                                                ∀ (N : ℕ),
                                                  edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N x ≤
                                                    1 + Real.log ((↑H - 1) / s) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_standard_oneHeavy_tree_return_charge


private theorem p07_oneHeavy_dense_fixture
    (law : StaticUnaryUnbiasedMutation 6)
    (hstandard : law = independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num) ∨
      law = zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)) :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let x : BitString 6 := fun k => decide (k.val < 3)
    ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ o 0 = false ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧ C o ≤ 3 ∧
      C o+98 < C x ∧
      ∀ N : ℕ, edgeSubset_positiveTreeReturnBudget ends w 106 law 0 1 o 99 N x ≤ 1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  let x : BitString 6 := fun k => decide (k.val < 3)
  let y : BitString 6 := fun k => decide (k.val = 1 ∨ k.val = 2 ∨ k.val = 3)
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by decide
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by intro k; fin_cases k <;> decide
  have hadj (z : BitString 6) (k : Fin 6) (hk : z k = true) :
      (edgeSubsetGraph ends z).Adj (ends k).1 (ends k).2 :=
    ⟨⟨k,hk,rfl⟩,hnoloop k⟩
  have hcheap (z : BitString 6) (h1 : z 1 = true) (h2 : z 2 = true) (h3 : z 3 = true) :
      (edgeSubsetGraph ends z).Connected := by
    have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h1
    have h03 : (edgeSubsetGraph ends z).Adj 0 3 := hadj z 2 h2
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 := hadj z 3 h3
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h02.reachable.trans h12.symm.reachable
    · exact h02.reachable
    · exact h03.reachable
  have hwithout : (edgeSubsetGraph ends (fun k => decide (k ≠ (0 : Fin 6)))).Connected :=
    hcheap _ (by decide) (by decide) (by decide)
  have hxconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (hadj x 0 (by decide)).reachable
    · exact (hadj x 1 (by decide)).reachable
    · exact (hadj x 2 (by decide)).reachable
  have hxfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hxconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hxfin,hcard]
    norm_num
  have hp : (∑ k : Fin 6, w k) < (106 : ℝ) := by norm_num [w,Fin.sum_univ_succ]
  obtain ⟨o,ho,hoe,hmin,hbound⟩ := edgeSubset_standard_oneHeavy_tree_return_charge
    ends hends hnoloop (by decide) 0 100 (by norm_num) hwithout 106 hp
    (1/6 : ℝ) (by norm_num) (by norm_num) (by norm_num) law hstandard 0 1 (by decide)
  have h20 : (2 : Fin 6) ≠ 0 := by decide
  have hco : C o ≤ 3 := by
    have h := hmin y (hcheap y (by decide) (by decide) (by decide))
    change C o ≤ C y at h
    have hy : C y = 3 := by
      change (∑ k : Fin 6, if y k then w k else 0) = 3
      simp only [Fin.sum_univ_succ]
      norm_num [y,w,h20]
    rwa [hy] at h
  have hcx : C x = 102 := by
    change (∑ k : Fin 6, if x k then w k else 0) = 102
    simp only [Fin.sum_univ_succ]
    norm_num [x,w,h20]
  refine ⟨o,ho,hoe,hmin,hco,by linarith only [hco,hcx],?_⟩
  have hb := hbound 99 (by norm_num) (by norm_num) x hx (by decide)
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat,show ((100 : ℝ)-1)/99 = 1 from by norm_num,
    Real.log_one,add_zero] at hb
  exact hb

example :
    let L := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
    let F := fun law : StaticUnaryUnbiasedMutation 6 =>
      let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
      let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
      let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
      let x : BitString 6 := fun k => decide (k.val < 3)
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ o 0 = false ∧
        (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧ C o ≤ 3 ∧
        C o+98 < C x ∧
        ∀ N : ℕ, edgeSubset_positiveTreeReturnBudget ends w 106 law 0 1 o 99 N x ≤ 1
    F L ∧ F Z := by
  exact ⟨p07_oneHeavy_dense_fixture _ (Or.inl rfl),p07_oneHeavy_dense_fixture _ (Or.inr rfl)⟩




/-- info: @edgeSubset_standard_oneHeavy_physical_runtime_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (hm : 4 ≤ m) (e : Fin m) (H : ℤ),
        ↑m < H →
          (edgeSubsetGraph ends fun k => decide (k ≠ e)).Connected →
            ∀ (penalty : ℝ),
              ∑ k, ↑(if k = e then H else 1) < penalty →
                ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
                  p = 1 / ↑m →
                    ∀ (law : StaticUnaryUnbiasedMutation m),
                      law = independentBitLaw p hp0 hp1 ∨ law = zeroToTwoBitLaw ⋯ p hp0 hp1 →
                        ∀ (i j : Fin m),
                          i ≠ j →
                            have w := fun k => ↑(if k = e then H else 1);
                            have C := fun z => ∑ k, if z k = true then w k else 0;
                            have P := law.transition (edgeSubsetFitness ends w penalty);
                            let J := edgeSubset_queryTransition ends w penalty law;
                            have q := law.weight {i, j};
                            ∃ o,
                              (edgeSubsetGraph ends o).IsTree ∧
                                o e = false ∧
                                  (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                                    ∀ (k : ℕ) (x : BitString m),
                                      (edgeSubsetGraph ends x).IsTree →
                                        have R :=
                                          if C x ≤ C o + ↑k then 0
                                          else (1 + Real.log (↑(Nat.card V - 1) * ↑H / (↑k + 1))) / q;
                                        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o + ↑k} x ≤
                                            ENNReal.ofReal R ∧
                                          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k}
                                                (x, x) ≤
                                              ENNReal.ofReal R ∧
                                            ∫⁻ (path : ℕ → BitString m × BitString m),
                                                transitionTrajectoryFirstHittingTime
                                                    {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o + ↑k} (x, x)
                                                    path +
                                                  1 ∂transitionTrajectoryMeasure J ⋯ (x, x) ≤
                                              if C x ≤ C o + ↑k then 1 else ENNReal.ofReal R -/
#guard_msgs in
#check @ECRuntime.edgeSubset_standard_oneHeavy_physical_runtime_bound


private theorem p07_oneHeavy_physical_fixture
    (law : StaticUnaryUnbiasedMutation 6)
    (hstandard : law = independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num) ∨
      law = zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)) :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
    let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
    let x : BitString 6 := fun k => decide (k.val < 3)
    let P := law.transition (edgeSubsetFitness ends w 106)
    let J := edgeSubset_queryTransition ends w 106 law
    let q := law.weight {0,1}
    let R := (1+Real.log ((300 : ℝ)/99))/q
    ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ o 0 = false ∧
      C o ≤ 3 ∧ C o+98 < C x ∧
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+98} x ≤ ENNReal.ofReal R ∧
      runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) ≤ ENNReal.ofReal R ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 106 law) (x,x)) ≤
          ENNReal.ofReal R ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o} (o,o) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 106 law) (o,o)) ≤ 1 := by
  classical
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
  let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
  let x : BitString 6 := fun k => decide (k.val < 3)
  obtain ⟨a,ha,hae,hamin,hca,hbada,_hcharge⟩ := p07_oneHeavy_dense_fixture law hstandard
  have hends : Function.Injective (fun k => s((ends k).1,(ends k).2)) := by decide
  have hnoloop : ∀ k, (ends k).1 ≠ (ends k).2 := by intro k; fin_cases k <;> decide
  have hwithout : (edgeSubsetGraph ends (fun k => decide (k ≠ (0 : Fin 6)))).Connected := by
    apply ha.connected.mono
    intro u v huv
    change (∃ k, a k = true ∧ s((ends k).1,(ends k).2) = s(u,v)) ∧ u ≠ v at huv
    obtain ⟨⟨k,hak,heq⟩,hne⟩ := huv
    have hk : k ≠ 0 := by intro hh; subst k; simp [hae] at hak
    exact ⟨⟨k,by simpa only [decide_eq_true_eq] using hk,heq⟩,hne⟩
  have hadj (k : Fin 6) (hk : x k = true) :
      (edgeSubsetGraph ends x).Adj (ends k).1 (ends k).2 :=
    ⟨⟨k,hk,rfl⟩,hnoloop k⟩
  have hxconn : (edgeSubsetGraph ends x).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (hadj 0 (by decide)).reachable
    · exact (hadj 1 (by decide)).reachable
    · exact (hadj 2 (by decide)).reachable
  have hxfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext z
    refine Sym2.inductionOn z ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have hcard : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have hx : (edgeSubsetGraph ends x).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hxconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hxfin,hcard]
    norm_num
  have hp : (∑ k : Fin 6, w k) < (106 : ℝ) := by norm_num [w,Fin.sum_univ_succ]
  obtain ⟨o,ho,hoe,hmin,hbounds⟩ := edgeSubset_standard_oneHeavy_physical_runtime_bound
    ends hends hnoloop (by decide) 0 100 (by norm_num) hwithout 106 hp
    (1/6 : ℝ) (by norm_num) (by norm_num) (by norm_num) law hstandard 0 1 (by decide)
  have hcoa : C o ≤ C a := hmin a ha.connected
  have hco : C o ≤ 3 := hcoa.trans hca
  have hbad : C o+98 < C x := by linarith only [hcoa,hbada]
  have hb := hbounds 98 x hx
  have hnum : (((Nat.card (Fin 4)-1 : ℕ) : ℝ)*(100 : ℝ)) = 300 := by norm_num
  have hs : (98 : ℝ)+1 = 99 := by norm_num
  have hn : ¬ C x ≤ C o+98 := not_le.mpr hbad
  simp only [Int.cast_ofNat,Nat.cast_ofNat,hnum] at hb
  change (let R := if C x ≤ C o+98 then 0 else
      (1+Real.log ((300 : ℝ)/(98+1)))/law.weight {0,1}
    runtimeSup (law.transition (edgeSubsetFitness ends w 106))
        {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+98} x ≤ ENNReal.ofReal R ∧
      runtimeSup (edgeSubset_queryTransition ends w 106 law)
        {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) ≤ ENNReal.ofReal R ∧
      (∫⁻ path : ℕ → (BitString 6 × BitString 6),
        transitionTrajectoryFirstHittingTime
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) path + 1
        ∂transitionTrajectoryMeasure (edgeSubset_queryTransition ends w 106 law)
          (edgeSubset_queryTransition_stochastic ends w 106 law) (x,x)) ≤
        if C x ≤ C o+98 then 1 else ENNReal.ofReal R) at hb
  simp only [hs,if_neg hn] at hb
  have hzero := (hbounds 0 o ho).2.2
  simp only [Nat.cast_zero,add_zero,le_refl,if_true] at hzero
  exact ⟨o,ho,hoe,hco,hbad,hb.1,hb.2.1,hb.2.2,hzero⟩

example :
    let L := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 6) (by decide) (1/6 : ℝ) (by norm_num) (by norm_num)
    let F := fun law : StaticUnaryUnbiasedMutation 6 =>
      let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
      let w : Fin 6 → ℝ := fun k => ((if k = 0 then 100 else 1 : ℤ) : ℝ)
      let C := fun z : BitString 6 => ∑ k, if z k then w k else 0
      let x : BitString 6 := fun k => decide (k.val < 3)
      let P := law.transition (edgeSubsetFitness ends w 106)
      let J := edgeSubset_queryTransition ends w 106 law
      let R := (1+Real.log ((300 : ℝ)/99))/law.weight {0,1}
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧ o 0 = false ∧
        C o ≤ 3 ∧ C o+98 < C x ∧
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+98} x ≤ ENNReal.ofReal R ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) ≤ ENNReal.ofReal R ∧
        (∫⁻ path : ℕ → (BitString 6 × BitString 6),
          transitionTrajectoryFirstHittingTime
            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+98} (x,x) path + 1
          ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 106 law) (x,x)) ≤
            ENNReal.ofReal R ∧
        (∫⁻ path : ℕ → (BitString 6 × BitString 6),
          transitionTrajectoryFirstHittingTime
            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o} (o,o) path + 1
          ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w 106 law) (o,o)) ≤ 1
    F L ∧ F Z := by
  exact ⟨p07_oneHeavy_physical_fixture _ (Or.inl rfl),p07_oneHeavy_physical_fixture _ (Or.inr rfl)⟩




/-- info: @edgeSubset_connected_removable_added_card : ∀ {V : Type u_1} [inst : Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (x : BitString m),
        (edgeSubsetGraph ends x).Connected →
          ∀ (D A : MutationMask m),
            (∀ i ∈ A, x i = false) →
              (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected →
                Finset.card A ≤
                  Finset.card D +
                    {i ∈ A | (edgeSubsetGraph ends (mutateWithMask x (D ∪ Finset.erase A i))).Connected}.card -/
#guard_msgs in
#check @ECRuntime.edgeSubset_connected_removable_added_card


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 5)
    let D : MutationMask 6 := {0}
    let A : MutationMask 6 := {1,4}
    let R := A.filter (fun i =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase i))).Connected)
    (edgeSubsetGraph ends x).Connected ∧
      (∀ i ∈ D, x i = true) ∧ (∀ i ∈ A, x i = false) ∧
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
      A.card = 2 ∧ D.card = 1 ∧ R.card = 1 ∧
      A.card ≤ D.card+R.card ∧ 1 ≤ R.card := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 5)
  let D : MutationMask 6 := {0}
  let A : MutationMask 6 := {1,4}
  let R := A.filter (fun i =>
    (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase i))).Connected)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inl (by decide))
  have hy : (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected :=
    hconn _ (Or.inr (by decide))
  have hD : ∀ i ∈ D, x i = true := by
    intro i hi
    have he : i = 0 := by simpa [D] using hi
    subst i
    decide
  have hA : ∀ i ∈ A, x i = false := by
    intro i hi
    have he : i = 1 ∨ i = 4 := by simpa [A] using hi
    rcases he with rfl | rfl <;> decide
  have hb := @edgeSubset_connected_removable_added_card (Fin 4) (Fin.fintype 4) 6 ends hends hnoloop x hx D A hA hy
  have hbound : A.card ≤ D.card+R.card := by
    rw [Finset.filter_congr_decidable] at hb
    exact hb
  have hneeded : ¬ (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase 1))).Connected := by
    intro hc
    obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial 0
    fin_cases v <;>
      norm_num [edgeSubsetGraph,ends,x,D,A,mutateWithMask,Fin.exists_fin_succ] at hv
    all_goals contradiction
  have hremovable : (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase 4))).Connected :=
    hconn _ (Or.inr (by decide))
  have hR : R = {4} := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiA,hci⟩ := Finset.mem_filter.mp hi
      have hh : i = 1 ∨ i = 4 := by simpa [A] using hiA
      rcases hh with rfl | rfl
      · exact False.elim (hneeded hci)
      · exact Finset.mem_singleton_self _
    · intro hi
      have hh : i = 4 := Finset.mem_singleton.mp hi
      subst i
      exact Finset.mem_filter.mpr ⟨by decide,hremovable⟩
  have hAc : A.card = 2 := by decide
  have hDc : D.card = 1 := by decide
  have hRc : R.card = 1 := by rw [hR]; simp
  have hlower : 1 ≤ R.card := by omega
  exact ⟨hx,hD,hA,hy,hAc,hDc,hRc,hbound,hlower⟩

/-- info: @edgeSubset_connected_capped_added_moment_le : ∀ {V : Type u_1} [inst : Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (x : BitString m),
        (edgeSubsetGraph ends x).Connected →
          ∀ (D K H : MutationMask m),
            Disjoint D K →
              (∀ i ∈ K, x i = false) →
                ∀ (b : ℕ) (p : ℝ),
                  0 ≤ p →
                    p ≤ 1 →
                      have S :=
                        {A ∈ Finset.powerset K |
                          (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧ Finset.card (A ∩ H) ≤ b};
                      ∑ A ∈ S, mutationMaskWeight p (D ∪ A) * ↑(Finset.card A) ≤
                        ((1 - p) * ↑(Finset.card D) + p * ↑(Finset.card K)) * ∑ A ∈ S, mutationMaskWeight p (D ∪ A) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_connected_capped_added_moment_le


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let x : BitString 6 := fun k => decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 5)
    let D : MutationMask 6 := {0}
    let K : MutationMask 6 := {1,4}
    let H : MutationMask 6 := {0,4}
    let p : ℝ := 1/6
    let S := K.powerset.filter (fun A =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧ (A ∩ H).card ≤ 0)
    let Z := ∑ A ∈ S, mutationMaskWeight p (D ∪ A)
    let M := ∑ A ∈ S, mutationMaskWeight p (D ∪ A)*(A.card : ℝ)
    S = {{1}} ∧ Z = 625/46656 ∧ M = 625/46656 ∧
      M ≤ ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*Z := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let x : BitString 6 := fun k => decide (k.val = 0 ∨ k.val = 3 ∨ k.val = 5)
  let D : MutationMask 6 := {0}
  let K : MutationMask 6 := {1,4}
  let H : MutationMask 6 := {0,4}
  let p : ℝ := 1/6
  let S := K.powerset.filter (fun A =>
    (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧ (A ∩ H).card ≤ 0)
  let Z := ∑ A ∈ S, mutationMaskWeight p (D ∪ A)
  let M := ∑ A ∈ S, mutationMaskWeight p (D ∪ A)*(A.card : ℝ)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inl (by decide))
  have hDK : Disjoint D K := by decide
  have hK : ∀ i ∈ K, x i = false := by
    intro i hi
    have he : i = 1 ∨ i = 4 := by simpa [K] using hi
    rcases he with rfl | rfl <;> decide
  have hb := @edgeSubset_connected_capped_added_moment_le (Fin 4) (Fin.fintype 4) 6
    ends hends hnoloop x hx D K H hDK hK 0 p (by norm_num [p]) (by norm_num [p])
  dsimp only at hb
  rw [Finset.filter_congr_decidable] at hb
  have hbound : M ≤ ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*Z := hb
  have hno : ¬ (edgeSubsetGraph ends (mutateWithMask x D)).Connected := by
    intro hc
    obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial 0
    fin_cases v <;> norm_num [edgeSubsetGraph,ends,x,D,mutateWithMask,Fin.exists_fin_succ] at hv
    all_goals contradiction
  have hy : (edgeSubsetGraph ends (mutateWithMask x (D ∪ {1})) ).Connected :=
    hconn _ (Or.inr (by decide))
  have hS : S = {{1}} := by
    ext A
    constructor
    · intro hAS
      obtain ⟨hAK,_hconn,hcap⟩ := Finset.mem_filter.mp hAS
      have hsub : A ⊆ ({1} : MutationMask 6) := by
        intro i hi
        have hiK := Finset.mem_powerset.mp hAK hi
        have he : i = 1 ∨ i = 4 := by simpa [K] using hiK
        rcases he with rfl | rfl
        · exact Finset.mem_singleton_self _
        · have hempty : A ∩ H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcap)
          have hmem : (4 : Fin 6) ∈ A ∩ H := Finset.mem_inter.mpr ⟨hi,by decide⟩
          rw [hempty] at hmem
          exact False.elim (Finset.notMem_empty _ hmem)
      have hne : A.Nonempty := by
        by_contra hn
        have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [he,Finset.union_empty] at _hconn
        exact hno _hconn
      obtain ⟨i,hi⟩ := hne
      have hi1 : i = 1 := Finset.mem_singleton.mp (hsub hi)
      have hEq : A = {1} := Finset.Subset.antisymm hsub (by
        intro j hj
        have hj1 : j = 1 := Finset.mem_singleton.mp hj
        simpa only [hj1,hi1] using hi)
      exact Finset.mem_singleton.mpr hEq
    · intro hA
      have hEq : A = {1} := Finset.mem_singleton.mp hA
      subst A
      exact Finset.mem_filter.mpr ⟨by decide,hy,by decide⟩
  have hZ : Z = 625/46656 := by
    dsimp only [Z]
    rw [hS]
    norm_num [p,D,mutationMaskWeight]
  have hM : M = 625/46656 := by
    dsimp only [M]
    rw [hS]
    norm_num [p,D,mutationMaskWeight]
  exact ⟨hS,hZ,hM,hbound⟩

/-- info: @edgeSubset_twoLevelCleanupPotential : {V : Type u_1} → {m : ℕ} → (Fin m → V × V) → MutationMask m → BitString m → ℝ -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoLevelCleanupPotential


/-- info: @edgeSubset_twoLevel_heavy_decrease_channel_nonneg : ∀ {V : Type u_1} [inst : Fintype V] {m : ℕ},
  0 < m →
    ∀ (ends : Fin m → V × V),
      (Function.Injective fun i => s((ends i).1, (ends i).2)) →
        (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
          ∀ (H : MutationMask m) (W : ℝ),
            ↑m < W →
              ∀ (penalty : ℝ) (x : BitString m),
                (edgeSubsetGraph ends x).Connected →
                  ¬(edgeSubsetGraph ends x).IsAcyclic →
                    ∀ (D K : MutationMask m),
                      (∀ i ∈ D, x i = true) →
                        (∀ i ∈ K, x i = false) →
                          0 < Finset.card (D ∩ H) →
                            have p := 1 / ↑m;
                            have w := fun i => if i ∈ H then W else 1;
                            have S :=
                              {A ∈ Finset.powerset K |
                                (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
                                  Finset.card (A ∩ H) ≤ Finset.card (D ∩ H) - 1};
                            0 ≤
                              ∑ A ∈ S,
                                mutationMaskWeight p (D ∪ A) *
                                  (edgeSubset_twoLevelCleanupPotential ends H x -
                                    edgeSubset_twoLevelCleanupPotential ends H
                                      (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A))) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoLevel_heavy_decrease_channel_nonneg


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let H : MutationMask 6 := {0}
    let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
    let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
    let D : MutationMask 6 := {0}
    let K : MutationMask 6 := {2,4}
    let y := mutateWithMask x (D ∪ K)
    let S := K.powerset.filter (fun A =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
        (A ∩ H).card ≤ (D ∩ H).card-1)
    edgeSubset_twoLevelCleanupPotential ends H x = 2 ∧
      (∅ : MutationMask 6) ∈ S ∧ oneCount x = 4 ∧ oneCount y = 5 ∧
      selectedAfterMask (edgeSubsetFitness ends w 200) x (D ∪ K) = y ∧
      0 ≤ ∑ A ∈ S, mutationMaskWeight (1/6 : ℝ) (D ∪ A)*
        (edgeSubset_twoLevelCleanupPotential ends H x-
          edgeSubset_twoLevelCleanupPotential ends H
            (selectedAfterMask (edgeSubsetFitness ends w 200) x (D ∪ A))) := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let H : MutationMask 6 := {0}
  let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
  let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
  let D : MutationMask 6 := {0}
  let K : MutationMask 6 := {2,4}
  let y := mutateWithMask x (D ∪ K)
  let S := K.powerset.filter (fun A =>
    (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
      (A ∩ H).card ≤ (D ∩ H).card-1)
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inr (by decide))
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    have h01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
    have h12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 3 (by decide)
    have h20 : (edgeSubsetGraph ends x).Adj 2 0 := (hadj x 1 (by decide)).symm
    let q : (edgeSubsetGraph ends x).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hq : q.IsCycle := by
      simp only [q,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
        SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.tail_cons,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and]
      decide
    intro ha
    exact ha q hq
  have hD : ∀ i ∈ D, x i = true := by
    intro i hi
    have he : i = 0 := by simpa [D] using hi
    subst i
    decide
  have hK : ∀ i ∈ K, x i = false := by
    intro i hi
    have he : i = 2 ∨ i = 4 := by simpa [K] using hi
    rcases he with rfl | rfl <;> decide
  have hb : 0 < (D ∩ H).card := by decide
  have hgain := @edgeSubset_twoLevel_heavy_decrease_channel_nonneg (Fin 4) (Fin.fintype 4) 6
    (by decide) ends hends hnoloop H 100 (by norm_num) 200 x hx hcycle D K hD hK hb
  dsimp only at hgain
  rw [Finset.filter_congr_decidable] at hgain
  have hresult : 0 ≤ ∑ A ∈ S, mutationMaskWeight (1/6 : ℝ) (D ∪ A)*
      (edgeSubset_twoLevelCleanupPotential ends H x-
        edgeSubset_twoLevelCleanupPotential ends H
          (selectedAfterMask (edgeSubsetFitness ends w 200) x (D ∪ A))) := hgain
  have hcx : oneCount x = 4 := by decide
  have hcy : oneCount y = 5 := by decide
  have hFx : edgeSubset_twoLevelCleanupPotential ends H x = 2 := by
    have ht : ¬ (edgeSubsetGraph ends x).IsTree := fun h => hcycle h.isAcyclic
    rw [edgeSubset_twoLevelCleanupPotential,if_neg ht]
    have hh : (H.filter (fun i => x i = true)).card = 1 := by decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    rw [hh,hcx,hv]
    norm_num
  have hempty : (∅ : MutationMask 6) ∈ S := by
    refine Finset.mem_filter.mpr ⟨by decide,?_,by decide⟩
    simpa only [Finset.union_empty] using
      hconn (mutateWithMask x D) (Or.inr (by decide))
  have hy : (edgeSubsetGraph ends y).Connected := hconn y (Or.inr (by decide))
  have hcomp (z : BitString 6) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI : Nonempty (Fin 4) := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have htx (i : Fin 6) : (if x i then w i else 0) =
      (bitValue (x i) : ℝ)+(if i = 0 then 99 else 0) := by
    by_cases hi : i = 0
    · subst i
      have hx0 : x (0 : Fin 6) = true := by decide
      have hw0 : w (0 : Fin 6) = 100 := by simp [w,H]
      rw [hx0,hw0]
      norm_num [bitValue]
    · have hwi : w i = 1 := by simp only [w,H,Finset.mem_singleton,if_neg hi]
      rw [hwi,if_neg hi]
      cases x i <;> simp [bitValue]
  have hty (i : Fin 6) : (if y i then w i else 0) = (bitValue (y i) : ℝ) := by
    by_cases hi : i = 0
    · subst i
      have hy0 : y (0 : Fin 6) = false := by decide
      rw [hy0]
      norm_num [bitValue]
    · have hwi : w i = 1 := by simp only [w,H,Finset.mem_singleton,if_neg hi]
      rw [hwi]
      cases y i <;> simp [bitValue]
  have hsel : selectedAfterMask (edgeSubsetFitness ends w 200) x (D ∪ K) = y := by
    apply elitistSelect_of_accepts
    dsimp only [Accepts,edgeSubsetFitness]
    rw [hcomp x hx,hcomp y hy]
    have hsx :
        (∑ i ∈ (@Finset.univ (Fin 6) (Fin.fintype 6)), if x i then w i else 0) =
          ∑ i ∈ (@Finset.univ (Fin 6) (Fin.fintype 6)),
            ((bitValue (x i) : ℝ)+(if i = 0 then 99 else 0)) :=
      Finset.sum_congr rfl (fun i _hi => htx i)
    have hsy :
        (∑ i ∈ (@Finset.univ (Fin 6) (Fin.fintype 6)), if y i then w i else 0) =
          ∑ i ∈ (@Finset.univ (Fin 6) (Fin.fintype 6)), (bitValue (y i) : ℝ) :=
      Finset.sum_congr rfl (fun i _hi => hty i)
    rw [hsx,hsy]
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [← Nat.cast_sum,← Nat.cast_sum]
    change -(200*((1 : ℕ) : ℝ)+((oneCount x : ℝ)+99)) ≤
      -(200*((1 : ℕ) : ℝ)+(oneCount y : ℝ))
    rw [hcx,hcy]
    norm_num
  exact ⟨hFx,hempty,hcx,hcy,hsel,hresult⟩

/-- info: @edgeSubset_twoLevel_nonbridge_reservation : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (H : MutationMask m) (W : ℝ),
        ↑m < W →
          ∀ (penalty : ℝ) (x : BitString m),
            (edgeSubsetGraph ends x).Connected →
              ¬(edgeSubsetGraph ends x).IsAcyclic →
                ∀ (e : Fin m),
                  x e = true →
                    (edgeSubsetGraph ends (mutateWithMask x {e})).Connected →
                      have p := 1 / ↑m;
                      have w := fun i => if i ∈ H then W else 1;
                      have K := {i | x i = false ∧ i ∉ H};
                      have F := edgeSubset_twoLevelCleanupPotential ends H;
                      mutationMaskWeight p {e} ≤
                        if e ∈ H then
                          ∑ A ∈ K.powerset,
                            mutationMaskWeight p (insert e A) *
                              (F x - F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)))
                        else
                          mutationMaskWeight p {e} *
                            (F x - F (selectedAfterMask (edgeSubsetFitness ends w penalty) x {e})) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_twoLevel_nonbridge_reservation


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let H : MutationMask 6 := {0}
    let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
    let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
    let K : MutationMask 6 := {2,4}
    let F := edgeSubset_twoLevelCleanupPotential ends H
    F x = 2 ∧ 0 < mutationMaskWeight (1/6 : ℝ) ({0} : MutationMask 6) ∧
      mutationMaskWeight (1/6 : ℝ) ({0} : MutationMask 6) ≤
        ∑ A ∈ K.powerset, mutationMaskWeight (1/6 : ℝ) (insert 0 A)*
          (F x-F (selectedAfterMask (edgeSubsetFitness ends w 200) x (insert 0 A))) ∧
      mutationMaskWeight (1/6 : ℝ) ({1} : MutationMask 6) ≤ mutationMaskWeight (1/6 : ℝ) ({1} : MutationMask 6)*
        (F x-F (selectedAfterMask (edgeSubsetFitness ends w 200) x {1})) := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let H : MutationMask 6 := {0}
  let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
  let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
  let K : MutationMask 6 := {2,4}
  let F := edgeSubset_twoLevelCleanupPotential ends H
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inr (by decide))
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    have h01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
    have h12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 3 (by decide)
    have h20 : (edgeSubsetGraph ends x).Adj 2 0 := (hadj x 1 (by decide)).symm
    let q : (edgeSubsetGraph ends x).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hq : q.IsCycle := by
      simp only [q,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
        SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.tail_cons,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and]
      decide
    intro ha
    exact ha q hq
  have hx0 : x (0 : Fin 6) = true := by decide
  have hx1 : x (1 : Fin 6) = true := by decide
  have hw0 : (edgeSubsetGraph ends (mutateWithMask x {0})).Connected :=
    hconn _ (Or.inr (by decide))
  have hw1 : (edgeSubsetGraph ends (mutateWithMask x {1})).Connected :=
    hconn _ (Or.inl (by decide))
  have hK : (@Finset.univ (Fin 6) (Fin.fintype 6)).filter
      (fun i => x i = false ∧ i ∉ H) = K := by decide
  have he0 : (0 : Fin 6) ∈ H := by decide
  have he1 : (1 : Fin 6) ∉ H := by decide
  have hheavy := @edgeSubset_twoLevel_nonbridge_reservation (Fin 4) (Fin.fintype 4) 6
    ends hends hnoloop H 100 (by norm_num) 200 x hx hcycle 0 hx0 hw0
  dsimp only at hheavy
  rw [if_pos he0,hK] at hheavy
  have hheavyResult : mutationMaskWeight (1/6 : ℝ) ({0} : MutationMask 6) ≤
      ∑ A ∈ K.powerset, mutationMaskWeight (1/6 : ℝ) (insert 0 A)*
        (F x-F (selectedAfterMask (edgeSubsetFitness ends w 200) x (insert 0 A))) := hheavy
  have hcheap := @edgeSubset_twoLevel_nonbridge_reservation (Fin 4) (Fin.fintype 4) 6
    ends hends hnoloop H 100 (by norm_num) 200 x hx hcycle 1 hx1 hw1
  dsimp only at hcheap
  rw [if_neg he1] at hcheap
  have hcheapResult : mutationMaskWeight (1/6 : ℝ) ({1} : MutationMask 6) ≤ mutationMaskWeight (1/6 : ℝ) ({1} : MutationMask 6)*
      (F x-F (selectedAfterMask (edgeSubsetFitness ends w 200) x {1})) := hcheap
  have hFx : F x = 2 := by
    have ht : ¬ (edgeSubsetGraph ends x).IsTree := fun h => hcycle h.isAcyclic
    dsimp only [F]
    rw [edgeSubset_twoLevelCleanupPotential,if_neg ht]
    have hh : (H.filter (fun i => x i = true)).card = 1 := by decide
    have hc : oneCount x = 4 := by decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    rw [hh,hc,hv]
    norm_num
  have hmass : 0 < mutationMaskWeight (1/6 : ℝ) ({0} : MutationMask 6) := by
    norm_num [mutationMaskWeight]
  exact ⟨hFx,hmass,hheavyResult,hcheapResult⟩


/-- info: @edgeSubset_independent_twoLevel_cleanup_drift : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (hm : 4 ≤ m)
  (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (H : MutationMask m) (W : ℝ),
        ↑m < W →
          ∀ (penalty : ℝ),
            (∑ i, if i ∈ H then W else 1) < penalty →
              ∀ (x : BitString m),
                (edgeSubsetGraph ends x).Connected →
                  ¬(edgeSubsetGraph ends x).IsAcyclic →
                    let p := 1 / ↑m;
                    have w := fun i => if i ∈ H then W else 1;
                    have law := independentBitLaw p ⋯ ⋯;
                    3 * (p * (1 - p) ^ (m - 1)) ≤
                      driftAt (law.transition (edgeSubsetFitness ends w penalty))
                        (edgeSubset_twoLevelCleanupPotential ends H) x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_independent_twoLevel_cleanup_drift


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let H : MutationMask 6 := {0}
    let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
    let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
    let F := edgeSubset_twoLevelCleanupPotential ends H
    let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    F x = 2 ∧ 0 < (3125/15552 : ℝ) ∧
      (3125/15552 : ℝ) ≤ driftAt (law.transition (edgeSubsetFitness ends w 1000)) F x := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let H : MutationMask 6 := {0}
  let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
  let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
  let F := edgeSubset_twoLevelCleanupPotential ends H
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inr (by decide))
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    have h01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
    have h12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 3 (by decide)
    have h20 : (edgeSubsetGraph ends x).Adj 2 0 := (hadj x 1 (by decide)).symm
    let q : (edgeSubsetGraph ends x).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hq : q.IsCycle := by
      simp only [q,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
        SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.tail_cons,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and]
      decide
    intro ha
    exact ha q hq
  let law := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  have hpenalty : (∑ i : Fin 6, if i ∈ H then (100 : ℝ) else 1) < 1000 := by
    calc
      _ ≤ ∑ _i : Fin 6, (100 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
      _ < 1000 := by norm_num
  have hd := @edgeSubset_independent_twoLevel_cleanup_drift (Fin 4) (Fin.fintype 4) 6
    (by norm_num) ends hends hnoloop H 100 (by norm_num) 1000 hpenalty x hx hcycle
  have hbound : 3*((1/6 : ℝ)*(1-1/6)^5) ≤
      driftAt (law.transition (edgeSubsetFitness ends w 1000)) F x := hd
  have hvalue : 3*((1/6 : ℝ)*(1-1/6)^5) = (3125/15552 : ℝ) := by norm_num
  rw [hvalue] at hbound
  have hFx : F x = 2 := by
    have ht : ¬ (edgeSubsetGraph ends x).IsTree := fun h => hcycle h.isAcyclic
    dsimp only [F]
    rw [edgeSubset_twoLevelCleanupPotential,if_neg ht]
    have hh : (H.filter (fun i => x i = true)).card = 1 := by decide
    have hc : oneCount x = 4 := by decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    rw [hh,hc,hv]
    norm_num
  exact ⟨hFx,by norm_num,hbound⟩



/-- info: @edgeSubset_zeroToTwo_twoLevel_cleanup_drift : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (hm : 4 ≤ m) (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (H : MutationMask m) (W : ℝ),
        ↑m < W →
          ∀ (penalty : ℝ),
            (∑ i, if i ∈ H then W else 1) < penalty →
              ∀ (x : BitString m),
                (edgeSubsetGraph ends x).Connected →
                  ¬(edgeSubsetGraph ends x).IsAcyclic →
                    let p := 1 / ↑m;
                    have w := fun i => if i ∈ H then W else 1;
                    have law := zeroToTwoBitLaw ⋯ p ⋯ ⋯;
                    3 * (p * (1 - p) ^ (m - 1)) ≤
                      driftAt (law.transition (edgeSubsetFitness ends w penalty))
                        (edgeSubset_twoLevelCleanupPotential ends H) x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_zeroToTwo_twoLevel_cleanup_drift


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let H : MutationMask 6 := {0}
    let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
    let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
    let F := edgeSubset_twoLevelCleanupPotential ends H
    let law := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
    F x = 2 ∧ 0 < (3125/15552 : ℝ) ∧
      (3125/15552 : ℝ) ≤ driftAt (law.transition (edgeSubsetFitness ends w 1000)) F x := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let H : MutationMask 6 := {0}
  let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
  let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
  let F := edgeSubset_twoLevelCleanupPotential ends H
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inr (by decide))
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    have h01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
    have h12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 3 (by decide)
    have h20 : (edgeSubsetGraph ends x).Adj 2 0 := (hadj x 1 (by decide)).symm
    let q : (edgeSubsetGraph ends x).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hq : q.IsCycle := by
      simp only [q,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
        SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.tail_cons,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and]
      decide
    intro ha
    exact ha q hq
  let law := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
  have hpenalty : (∑ i : Fin 6, if i ∈ H then (100 : ℝ) else 1) < 1000 := by
    calc
      _ ≤ ∑ _i : Fin 6, (100 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
      _ < 1000 := by norm_num
  have hd := @edgeSubset_zeroToTwo_twoLevel_cleanup_drift (Fin 4) (Fin.fintype 4) 6
    (by norm_num) ends hends hnoloop H 100 (by norm_num) 1000 hpenalty x hx hcycle
  have hbound : 3*((1/6 : ℝ)*(1-1/6)^5) ≤
      driftAt (law.transition (edgeSubsetFitness ends w 1000)) F x := hd
  have hvalue : 3*((1/6 : ℝ)*(1-1/6)^5) = (3125/15552 : ℝ) := by norm_num
  rw [hvalue] at hbound
  have hFx : F x = 2 := by
    have ht : ¬ (edgeSubsetGraph ends x).IsTree := fun h => hcycle h.isAcyclic
    dsimp only [F]
    rw [edgeSubset_twoLevelCleanupPotential,if_neg ht]
    have hh : (H.filter (fun i => x i = true)).card = 1 := by decide
    have hc : oneCount x = 4 := by decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    rw [hh,hc,hv]
    norm_num
  exact ⟨hFx,by norm_num,hbound⟩



/-- info: @edgeSubset_standard_twoLevel_tree_cleanup_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (hm : 4 ≤ m) (H : MutationMask m) (W : ℝ),
        ↑m < W →
          ∀ (penalty : ℝ),
            (∑ i, if i ∈ H then W else 1) < penalty →
              ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
                p = 1 / ↑m →
                  ∀ (law : StaticUnaryUnbiasedMutation m),
                    law = independentBitLaw p hp0 hp1 ∨ law = zeroToTwoBitLaw ⋯ p hp0 hp1 →
                      ∀ (i j : Fin m),
                        i ≠ j →
                          ∀ (t x : BitString m),
                            (edgeSubsetGraph ends t).IsTree →
                              (edgeSubsetGraph ends x).Connected →
                                ((∑ k, if x k = true then if k ∈ H then W else 1 else 0) ≤
                                    ∑ k, if t k = true then if k ∈ H then W else 1 else 0) →
                                  have w := fun k => if k ∈ H then W else 1;
                                  have P := law.transition (edgeSubsetFitness ends w penalty);
                                  let T := {z | (edgeSubsetGraph ends z).IsTree};
                                  runtimeSup P T x ≤
                                      ENNReal.ofReal
                                        ((3 * (p * (1 - p) ^ (m - 1)))⁻¹ *
                                          edgeSubset_twoLevelCleanupPotential ends H x) ∧
                                    runtimeSup P T x ≤ ENNReal.ofReal (law.weight {i, j})⁻¹ -/
#guard_msgs in
#check @ECRuntime.edgeSubset_standard_twoLevel_tree_cleanup_bound


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let H : MutationMask 6 := {0,2}
    let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
    let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
    let t : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3)
    let F := edgeSubset_twoLevelCleanupPotential ends H
    let I := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
    let T : Set (BitString 6) := {z | (edgeSubsetGraph ends z).IsTree}
    (edgeSubsetGraph ends t).IsTree ∧
      selectedAfterMask (edgeSubsetFitness ends w 1000) t {1,2,5} = x ∧ F x = 2 ∧
      runtimeSup (I.transition (edgeSubsetFitness ends w 1000)) T x ≤ ENNReal.ofReal (31104/3125 : ℝ) ∧
      runtimeSup (I.transition (edgeSubsetFitness ends w 1000)) T x ≤ ENNReal.ofReal ((I.weight {0,1})⁻¹) ∧
      runtimeSup (Z.transition (edgeSubsetFitness ends w 1000)) T x ≤ ENNReal.ofReal (31104/3125 : ℝ) ∧
      runtimeSup (Z.transition (edgeSubsetFitness ends w 1000)) T x ≤ ENNReal.ofReal ((Z.weight {0,1})⁻¹) := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let H : MutationMask 6 := {0,2}
  let w : Fin 6 → ℝ := fun i => if i ∈ H then 100 else 1
  let x : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5)
  let t : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3)
  let F := edgeSubset_twoLevelCleanupPotential ends H
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have hconn (z : BitString 6)
      (hz : (z 0 = true ∧ z 3 = true ∧ z 5 = true) ∨
        (z 1 = true ∧ z 3 = true ∧ z 5 = true)) :
      (edgeSubsetGraph ends z).Connected := by
    have h12 : (edgeSubsetGraph ends z).Adj 1 2 :=
      hadj z 3 (by rcases hz with h | h <;> exact h.2.1)
    have h23 : (edgeSubsetGraph ends z).Adj 2 3 :=
      hadj z 5 (by rcases hz with h | h <;> exact h.2.2)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    rcases hz with h | h
    · have h01 : (edgeSubsetGraph ends z).Adj 0 1 := hadj z 0 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · have h02 : (edgeSubsetGraph ends z).Adj 0 2 := hadj z 1 h.1
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h02.reachable.trans h12.symm.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  have hx : (edgeSubsetGraph ends x).Connected := hconn x (Or.inr (by decide))
  have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
    have h01 : (edgeSubsetGraph ends x).Adj 0 1 := hadj x 0 (by decide)
    have h12 : (edgeSubsetGraph ends x).Adj 1 2 := hadj x 3 (by decide)
    have h20 : (edgeSubsetGraph ends x).Adj 2 0 := (hadj x 1 (by decide)).symm
    let q : (edgeSubsetGraph ends x).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hq : q.IsCycle := by
      simp only [q,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
        SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.tail_cons,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and]
      decide
    intro ha
    exact ha q hq
  let I := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let Z := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
  let T : Set (BitString 6) := {z | (edgeSubsetGraph ends z).IsTree}
  have htconn : (edgeSubsetGraph ends t).Connected := by
    have h01 : (edgeSubsetGraph ends t).Adj 0 1 := hadj t 0 (by decide)
    have h03 : (edgeSubsetGraph ends t).Adj 0 3 := hadj t 2 (by decide)
    have h12 : (edgeSubsetGraph ends t).Adj 1 2 := hadj t 3 (by decide)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  have htfin : (edgeSubsetGraph ends t).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),3),s((1 : Fin 4),2)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,t,Fin.exists_fin_succ]
    all_goals decide
  have htcard : ({s((0 : Fin 4),1),s((0 : Fin 4),3),s((1 : Fin 4),2)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have ht : (edgeSubsetGraph ends t).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨htconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,htfin,htcard]
    norm_num
  have hwval (i : Fin 6) : w i = if i.val = 0 ∨ i.val = 2 then (100 : ℝ) else 1 := by
    have hh : i ∈ H ↔ i.val = 0 ∨ i.val = 2 := by
      fin_cases i <;> decide
    dsimp only [w]
    simp only [hh]
  have hcx : (∑ k : Fin 6, if x k then w k else 0) = 103 := by
    simp_rw [hwval]
    norm_num [Fin.sum_univ_succ,x]
  have hct : (∑ k : Fin 6, if t k then w k else 0) = 201 := by
    simp_rw [hwval]
    norm_num [Fin.sum_univ_succ,t]
  have hcost : (∑ k : Fin 6, if x k then w k else 0) ≤ ∑ k : Fin 6, if t k then w k else 0 := by
    rw [hcx,hct]
    norm_num
  have hraw : mutateWithMask t ({1,2,5} : MutationMask 6) = x := by
    funext i
    fin_cases i <;> decide
  have hcomp (z : BitString 6) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have ha : Accepts (edgeSubsetFitness ends w 1000) t x := by
    dsimp only [Accepts,edgeSubsetFitness]
    rw [hcomp t htconn,hcomp x hx]
    simp only [Nat.cast_one,mul_one]
    rw [hcx,hct]
    norm_num
  have hselected : selectedAfterMask (edgeSubsetFitness ends w 1000) t {1,2,5} = x := by
    change elitistSelect (edgeSubsetFitness ends w 1000) t (mutateWithMask t {1,2,5}) = x
    rw [hraw]
    exact elitistSelect_of_accepts _ t x ha
  have hpenalty : (∑ i : Fin 6, if i ∈ H then (100 : ℝ) else 1) < 1000 := by
    calc
      _ ≤ ∑ _i : Fin 6, (100 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
      _ < 1000 := by norm_num
  have hFx : F x = 2 := by
    have hnt : ¬ (edgeSubsetGraph ends x).IsTree := fun h => hcycle h.isAcyclic
    dsimp only [F]
    rw [edgeSubset_twoLevelCleanupPotential,if_neg hnt]
    have hh : (H.filter (fun i => x i = true)).card = 1 := by decide
    have hc : oneCount x = 4 := by decide
    have hv : Nat.card (Fin 4) = 4 := by simp
    rw [hh,hc,hv]
    norm_num
  have hi := @edgeSubset_standard_twoLevel_tree_cleanup_bound (Fin 4) (Fin.fintype 4) 6
    ends hends hnoloop (by norm_num) H 100 (by norm_num) 1000 hpenalty
    (1/6) (by norm_num) (by norm_num) rfl I (Or.inl rfl) 0 1 (by decide) t x ht hx hcost
  have hz := @edgeSubset_standard_twoLevel_tree_cleanup_bound (Fin 4) (Fin.fintype 4) 6
    ends hends hnoloop (by norm_num) H 100 (by norm_num) 1000 hpenalty
    (1/6) (by norm_num) (by norm_num) rfl Z (Or.inr rfl) 0 1 (by decide) t x ht hx hcost
  dsimp only at hi hz
  change runtimeSup (I.transition (edgeSubsetFitness ends w 1000)) T x ≤
    ENNReal.ofReal ((3*((1/6 : ℝ)*(1-1/6)^5))⁻¹*F x) ∧ _ at hi
  change runtimeSup (Z.transition (edgeSubsetFitness ends w 1000)) T x ≤
    ENNReal.ofReal ((3*((1/6 : ℝ)*(1-1/6)^5))⁻¹*F x) ∧ _ at hz
  have hvalue : (3*((1/6 : ℝ)*(1-1/6)^5))⁻¹*F x = (31104/3125 : ℝ) := by
    rw [hFx]
    norm_num
  rw [hvalue] at hi hz
  exact ⟨ht,hselected,hFx,hi.1,hi.2,hz.1,hz.2⟩



/-- info: @edgeSubset_exists_double_exchange_pair_gain_bound : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      0 < m →
        ∀ (w : Fin m → ℝ),
          (∀ (i : Fin m), 0 ≤ w i) →
            ∀ (penalty : ℝ),
              ∑ i, w i < penalty →
                ∃ wmax,
                  (∃ i, w i = wmax) ∧
                    (∀ (i : Fin m), w i ≤ wmax) ∧
                      ∀ (t o : BitString m),
                        (edgeSubsetGraph ends t).IsTree →
                          (edgeSubsetGraph ends o).Connected →
                            have C := fun z => ∑ i, if z i = true then w i else 0;
                            have ν := ↑(Nat.card V - 1);
                            2 * (C t - C o) - ν * (ν * wmax - C t) ≤
                              ∑ M with Finset.card M = 2,
                                (C t - C (selectedAfterMask (edgeSubsetFitness ends w penalty) t M)) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_double_exchange_pair_gain_bound


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let w : Fin 6 → ℝ := fun i => if i.val < 3 then 100 else 1
    let t : BitString 6 := fun i => decide (i.val < 3)
    let o : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 3 ∨ i.val = 5)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧ wmax = 100 ∧
      C t-C o = 198 ∧ (396 : ℝ) ≤
        ∑ M ∈ ((Finset.univ : Finset (MutationMask 6)).filter (fun L : MutationMask 6 => L.card = 2)),
          (C t-C (selectedAfterMask (edgeSubsetFitness ends w 1000) t M)) := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let w : Fin 6 → ℝ := fun i => if i.val < 3 then 100 else 1
  let t : BitString 6 := fun i => decide (i.val < 3)
  let o : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 3 ∨ i.val = 5)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have htconn : (edgeSubsetGraph ends t).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (hadj t 0 (by decide)).reachable
    · exact (hadj t 1 (by decide)).reachable
    · exact (hadj t 2 (by decide)).reachable
  have htfin : (edgeSubsetGraph ends t).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,t,Fin.exists_fin_succ]
    all_goals decide
  have htcard : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have ht : (edgeSubsetGraph ends t).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨htconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,htfin,htcard]
    norm_num
  have ho : (edgeSubsetGraph ends o).Connected := by
    have h01 : (edgeSubsetGraph ends o).Adj 0 1 := hadj o 0 (by decide)
    have h12 : (edgeSubsetGraph ends o).Adj 1 2 := hadj o 3 (by decide)
    have h23 : (edgeSubsetGraph ends o).Adj 2 3 := hadj o 5 (by decide)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hw (i : Fin 6) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs <;> norm_num
  have hwupper (i : Fin 6) : w i ≤ 100 := by
    dsimp only [w]
    split_ifs <;> norm_num
  have hpenalty : (∑ i : Fin 6, w i) < 1000 := by
    calc
      _ ≤ ∑ _i : Fin 6, (100 : ℝ) := Finset.sum_le_sum (fun i _ => hwupper i)
      _ < 1000 := by norm_num
  obtain ⟨wmax,hatt,hmax,hbound⟩ :=
    @edgeSubset_exists_double_exchange_pair_gain_bound (Fin 4) (Fin.fintype 4) 6
      ends hends hnoloop (by decide) w hw 1000 hpenalty
  obtain ⟨i,hi⟩ := hatt
  have h100 : wmax = 100 := by
    have h0 := hmax (0 : Fin 6)
    change (100 : ℝ) ≤ wmax at h0
    have hu : wmax ≤ 100 := by rw [← hi]; exact hwupper i
    exact le_antisymm hu h0
  have hct : C t = 300 := by norm_num [C,t,w,Fin.sum_univ_succ]
  have h20 : (2 : Fin 6) ≠ 0 := by decide
  have hco : C o = 102 := by norm_num [C,o,w,Fin.sum_univ_succ,h20]
  have hgap : C t-C o = 198 := by rw [hct,hco]; norm_num
  have hb := hbound t o ht ho
  dsimp only at hb
  change 2*(C t-C o)-((Nat.card (Fin 4)-1 : ℕ) : ℝ)*
    (((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax-C t) ≤ _ at hb
  have hnum : 2*(C t-C o)-((Nat.card (Fin 4)-1 : ℕ) : ℝ)*
      (((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax-C t) = (396 : ℝ) := by
    rw [hct,hco,h100]
    norm_num
  rw [hnum] at hb
  exact ⟨wmax,⟨i,hi⟩,hmax,h100,hgap,hb⟩



/-- info: @edgeSubset_exists_pair_log_surplus : ∀ {V : Type u_1} [Fintype V] {m : ℕ} (ends : Fin m → V × V),
  (Function.Injective fun i => s((ends i).1, (ends i).2)) →
    (∀ (i : Fin m), (ends i).1 ≠ (ends i).2) →
      ∀ (W : Fin m → ℤ),
        (∀ (i : Fin m), 0 < W i) →
          ∀ (penalty : ℝ),
            ∑ i, ↑(W i) < penalty →
              (edgeSubsetGraph ends fun x => true).Connected →
                ∀ (law : StaticUnaryUnbiasedMutation m) (i j : Fin m),
                  i ≠ j →
                    have w := fun i => ↑(W i);
                    have C := fun z => ∑ i, if z i = true then w i else 0;
                    ∃ o,
                      (edgeSubsetGraph ends o).IsTree ∧
                        (∀ (z : BitString m), (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
                          ∃ wmax,
                            (∃ i, w i = wmax) ∧
                              (∀ (i : Fin m), w i ≤ wmax) ∧
                                ∀ (k : ℕ) (t : BitString m),
                                  (edgeSubsetGraph ends t).IsTree →
                                    C o + ↑k < C t →
                                      have ν := ↑(Nat.card V - 1);
                                      have G := C t - C o;
                                      have D := ν * wmax - C t;
                                      have B := fun z =>
                                        if C z ≤ C o + ↑k then 0 else 1 + Real.log ((C z - C o) / (↑k + 1));
                                      law.weight {i, j} * (2 - ν * D / G) ≤
                                        ∑ M with Finset.card M = 2,
                                          law.weight M *
                                            (B t - B (selectedAfterMask (edgeSubsetFitness ends w penalty) t M)) -/
#guard_msgs in
#check @ECRuntime.edgeSubset_exists_pair_log_surplus


example :
    let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    let W : Fin 6 → ℤ := fun i => if i.val < 3 then 100 else 1
    let w : Fin 6 → ℝ := fun i => (W i : ℝ)
    let t : BitString 6 := fun i => decide (i.val < 3)
    let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
    let I := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
    ∀ law : StaticUnaryUnbiasedMutation 6, law = I ∨ law = Z →
      ∃ o : BitString 6, (edgeSubsetGraph ends o).IsTree ∧
        (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
        ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
          wmax = 100 ∧ C o ≤ 102 ∧ 0 < law.weight {0,1} ∧
          let B := fun z : BitString 6 => if C z ≤ C o+0 then 0 else
            1+Real.log ((C z-C o)/((0 : ℝ)+1))
          2*law.weight {0,1} ≤
            ∑ M ∈ ((Finset.univ : Finset (MutationMask 6)).filter
                (fun L : MutationMask 6 => L.card = 2)),
              law.weight M*(B t-B (selectedAfterMask (edgeSubsetFitness ends w 1000) t M)) := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let W : Fin 6 → ℤ := fun i => if i.val < 3 then 100 else 1
  let w : Fin 6 → ℝ := fun i => (W i : ℝ)
  let t : BitString 6 := fun i => decide (i.val < 3)
  let y : BitString 6 := fun i => decide (i.val = 0 ∨ i.val = 3 ∨ i.val = 5)
  let C := fun z : BitString 6 => ∑ i, if z i then w i else 0
  have hends : Function.Injective (fun i => s((ends i).1,(ends i).2)) := by decide
  have hnoloop : ∀ i, (ends i).1 ≠ (ends i).2 := by intro i; fin_cases i <;> decide
  have hadj (z : BitString 6) (i : Fin 6) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 :=
    ⟨⟨i,hi,rfl⟩,hnoloop i⟩
  have htconn : (edgeSubsetGraph ends t).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (hadj t 0 (by decide)).reachable
    · exact (hadj t 1 (by decide)).reachable
    · exact (hadj t 2 (by decide)).reachable
  have htfin : (edgeSubsetGraph ends t).edgeFinset =
      {s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,t,Fin.exists_fin_succ]
    all_goals decide
  have htcard : ({s((0 : Fin 4),1),s((0 : Fin 4),2),s((0 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
  have ht : (edgeSubsetGraph ends t).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨htconn,?_⟩
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,htfin,htcard]
    norm_num
  have hy : (edgeSubsetGraph ends y).Connected := by
    have h01 : (edgeSubsetGraph ends y).Adj 0 1 := hadj y 0 (by decide)
    have h12 : (edgeSubsetGraph ends y).Adj 1 2 := hadj y 3 (by decide)
    have h23 : (edgeSubsetGraph ends y).Adj 2 3 := hadj y 5 (by decide)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hw (i : Fin 6) : 0 < W i := by
    dsimp only [W]
    split_ifs <;> norm_num
  have hwupper (i : Fin 6) : w i ≤ 100 := by
    dsimp only [w,W]
    split_ifs <;> norm_num
  have hpenalty : (∑ i : Fin 6, w i) < 1000 := by
    calc
      _ ≤ ∑ _i : Fin 6, (100 : ℝ) := Finset.sum_le_sum (fun i _ => hwupper i)
      _ < 1000 := by norm_num
  let I := independentBitLaw (n := 6) (1/6 : ℝ) (by norm_num) (by norm_num)
  let Z := zeroToTwoBitLaw (m := 6) (by norm_num) (1/6 : ℝ) (by norm_num) (by norm_num)
  have hambient : (edgeSubsetGraph ends (fun _ => true)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (hadj (fun _ => true) 0 rfl).reachable
    · exact (hadj (fun _ => true) 1 rfl).reachable
    · exact (hadj (fun _ => true) 2 rfl).reachable
  have hct : C t = 300 := by norm_num [C,t,w,W,Fin.sum_univ_succ]
  have h20 : (2 : Fin 6) ≠ 0 := by decide
  have hcy : C y = 102 := by norm_num [C,y,w,W,Fin.sum_univ_succ,h20]
  dsimp only
  intro law hstandard
  obtain ⟨o,ho,hmin,wmax,hatt,hmax,hbound⟩ :=
    @edgeSubset_exists_pair_log_surplus (Fin 4) (Fin.fintype 4) 6
      ends hends hnoloop W hw 1000 hpenalty hambient law 0 1 (by decide)
  obtain ⟨i,hi⟩ := hatt
  have h100 : wmax = 100 := by
    have h0 := hmax (0 : Fin 6)
    change (100 : ℝ) ≤ wmax at h0
    have hu : wmax ≤ 100 := by rw [← hi]; exact hwupper i
    exact le_antisymm hu h0
  have hco : C o ≤ 102 := (hmin y hy).trans_eq hcy
  have hbad : C o+(0 : ℝ) < C t := by rw [hct]; linarith only [hco]
  have hq : 0 < law.weight {0,1} := by
    rcases hstandard with rfl | rfl
    · change 0 < mutationMaskWeight (1/6 : ℝ) ({0,1} : MutationMask 6)
      norm_num [mutationMaskWeight]
    · exact ((zeroToTwoBitLaw_mask_probabilities (m := 6) (by decide) (1/6 : ℝ)
        (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num)) {0,1} (by simp)
  have hb := hbound 0 t ht (by simpa only [Nat.cast_zero] using hbad)
  dsimp only at hb
  simp only [Nat.cast_zero] at hb
  let B := fun z : BitString 6 => if C z ≤ C o+0 then 0 else
    1+Real.log ((C z-C o)/((0 : ℝ)+1))
  change law.weight {0,1}*(2-((Nat.card (Fin 4)-1 : ℕ) : ℝ)*
    (((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax-C t)/(C t-C o)) ≤
    ∑ M ∈ ((Finset.univ : Finset (MutationMask 6)).filter
      (fun L : MutationMask 6 => L.card = 2)),
      law.weight M*(B t-B (selectedAfterMask (edgeSubsetFitness ends w 1000) t M)) at hb
  have hn : law.weight {0,1}*(2-((Nat.card (Fin 4)-1 : ℕ) : ℝ)*
      (((Nat.card (Fin 4)-1 : ℕ) : ℝ)*wmax-C t)/(C t-C o)) = 2*law.weight {0,1} := by
    have hv : ((Nat.card (Fin 4)-1 : ℕ) : ℝ) = 3 := by norm_num
    rw [hv,h100,hct]
    norm_num [mul_comm]
  rw [hn] at hb
  exact ⟨o,ho,hmin,wmax,⟨i,hi⟩,hmax,h100,hco,hq,hb⟩




-- Exact intrinsic positive-TREE-return occupation accounting.
/-- info: @edgeSubset_positiveTreeReturnBudget_occupation_identity : ∀ {V : Type u_1} {m : ℕ} (ends : Fin m → V × V)
  (w : Fin m → ℝ) (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (o : BitString m) (s : ℝ) (N : ℕ)
  (x : BitString m),
  have C := fun z => ∑ r, if z r = true then w r else 0;
  have P := law.transition (edgeSubsetFitness ends w penalty);
  let T := {z | (edgeSubsetGraph ends z).IsTree};
  have B := fun z => if C z - C o < s then 0 else 1 + Real.log ((C z - C o) / s);
  have q := law.weight {i, j};
  have K := fun f z => if z ∈ T then 0 else expectedValueAfter P f z;
  have H := fun z => if z ∈ T then 0 else B z;
  have D := fun z => if z ∈ T then 0 else driftAt P B z - q;
  B x - edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N x =
    driftAt P B x - q + expectedValueAfter P (K^[N] H) x + ∑ r ∈ Finset.range N, expectedValueAfter P (K^[r] D) x -/
#guard_msgs in
#check @ECRuntime.edgeSubset_positiveTreeReturnBudget_occupation_identity


/-- A source-valid triangle with a bridge: the all-edge genotype is cyclic
but has a positive log boundary, so stopping at a cyclic genotype instead of
literal TREE would incorrectly remove the terminal term. Both original laws
have positive pair mass, and the identity holds at every finite horizon. -/
example :
    let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(0,2),(2,3)]
    let x : BitString 4 := fun _ => true
    let o : BitString 4 := fun r => decide (r.val ≠ 2)
    let C := fun z : BitString 4 => ∑ r : Fin 4, if z r then (1 : ℝ) else 0
    let B := fun z => if C z-C o < 1 then 0 else 1+Real.log ((C z-C o)/1)
    let T : Set (BitString 4) := {z | (edgeSubsetGraph ends z).IsTree}
    let H := fun z => if z ∈ T then (0 : ℝ) else B z
    let I := independentBitLaw (n := 4) (1/4 : ℝ) (by norm_num) (by norm_num)
    let Z := zeroToTwoBitLaw (m := 4) (by decide) (1/4 : ℝ) (by norm_num) (by norm_num)
    (edgeSubsetGraph ends o).IsTree ∧ H x = 1 ∧ H o = 0 ∧
      ∀ law : StaticUnaryUnbiasedMutation 4, law = I ∨ law = Z →
        let P := law.transition (edgeSubsetFitness ends (fun _ => 1) 5)
        let q := law.weight {0,1}
        let K := fun (f : BitString 4 → ℝ) z => if z ∈ T then 0 else expectedValueAfter P f z
        let D := fun z => if z ∈ T then 0 else driftAt P B z-q
        0 < q ∧ ∀ N,
          B x-edgeSubset_positiveTreeReturnBudget ends (fun _ => 1) 5 law 0 1 o 1 N x =
            driftAt P B x-q+expectedValueAfter P ((K^[N]) H) x+
              ∑ r ∈ Finset.range N, expectedValueAfter P ((K^[r]) D) x := by
  classical
  let ends : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(1,2),(0,2),(2,3)]
  let x : BitString 4 := fun _ => true
  let o : BitString 4 := fun r => decide (r.val ≠ 2)
  let C := fun z : BitString 4 => ∑ r : Fin 4, if z r then (1 : ℝ) else 0
  let B := fun z => if C z-C o < 1 then 0 else 1+Real.log ((C z-C o)/1)
  let T : Set (BitString 4) := {z | (edgeSubsetGraph ends z).IsTree}
  let H := fun z => if z ∈ T then (0 : ℝ) else B z
  have hadj (z : BitString 4) (i : Fin 4) (hi : z i = true) :
      (edgeSubsetGraph ends z).Adj (ends i).1 (ends i).2 := by
    refine ⟨⟨i,hi,rfl⟩,?_⟩
    fin_cases i <;> decide
  have hoc : (edgeSubsetGraph ends o).Connected := by
    have h01 := hadj o 0 (by decide)
    have h12 := hadj o 1 (by decide)
    have h23 := hadj o 3 (by decide)
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hofin : (edgeSubsetGraph ends o).edgeFinset =
      {s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,o,Fin.exists_fin_succ]
    all_goals decide
  have hxfin : (edgeSubsetGraph ends x).edgeFinset =
      {s((0 : Fin 4),1),s((1 : Fin 4),2),s((0 : Fin 4),2),s((2 : Fin 4),3)} := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [SimpleGraph.mem_edgeFinset,edgeSubsetGraph,ends,x,Fin.exists_fin_succ]
    all_goals decide
  have ho : (edgeSubsetGraph ends o).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hoc,?_⟩
    have hn : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((2 : Fin 4),3)} :
      Finset (Sym2 (Fin 4))).card = 3 := by decide
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hofin,hn]
    norm_num
  have hx : ¬ (edgeSubsetGraph ends x).IsTree := by
    intro ht
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hxfin] at hc
    have hn : ({s((0 : Fin 4),1),s((1 : Fin 4),2),s((0 : Fin 4),2),
      s((2 : Fin 4),3)} : Finset (Sym2 (Fin 4))).card = 4 := by decide
    rw [hn] at hc
    norm_num at hc
  refine ⟨ho,?_,?_,?_⟩
  · change H x = 1
    have hxt : x ∉ T := hx
    simp only [H,if_neg hxt]
    have hco : C o = 3 := by
      dsimp only [C]
      simp only [Fin.sum_univ_succ]
      norm_num [o]
    have hcx : C x = 4 := by norm_num [C,x]
    norm_num [B,hco,hcx]
  · change H o = 0
    exact if_pos ho
  · intro law hstandard
    refine ⟨?_,?_⟩
    · rcases hstandard with rfl | rfl
      · change 0 < mutationMaskWeight (1/4 : ℝ) ({0,1} : MutationMask 4)
        norm_num [mutationMaskWeight]
      · exact ((zeroToTwoBitLaw_mask_probabilities (m := 4) (by decide) (1/4 : ℝ)
          (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num)) {0,1} (by simp)
    · intro N
      exact edgeSubset_positiveTreeReturnBudget_occupation_identity
        ends (fun _ => 1) 5 law 0 1 o 1 N x


end ECRuntimeTest
