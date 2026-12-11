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

/-! Transitive axiom guards for P07. Moved verbatim from the combined
statement-pin module to match the baseline checker; no checks are duplicated. -/

namespace ECRuntimeTest

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_progress_mass_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_progress_mass_lower_bound

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_fixedTarget_runtimeSup_le_harmonic

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_worstStart_fixedTarget_runtimeSup_le_harmonic

/-- info: 'ECRuntime.binomialHarmonicUpperTargetCorrection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.binomialHarmonicUpperTargetCorrection

/-- info: 'ECRuntime.binomialHarmonicUpperTargetCorrection_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.binomialHarmonicUpperTargetCorrection_bounds

/-- info: 'ECRuntime.stage260_sum_by_zeroCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.stage260_sum_by_zeroCount

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_runtimeMean_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_runtimeMean_le

/-- info: 'ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_bound

/-- info: 'ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.binomialHarmonicUpperTargetCorrection_scaled_tendsto_zero

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_even_eventual_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_even_eventual_upper

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_eventual_upper

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.oneMaxUnary_uniformFixedTarget_allDimension_evaluations_eventual_upper

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformFirstCrossing_exact_eq_skip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformFirstCrossing_exact_eq_skip

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevel_exitMass_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevel_exitMass_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_finiteLevelSurvival_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_finiteLevelSurvival_eq_pow

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_boundary_runtimeSup_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_boundary_runtimeSup_ne_top

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformEventualExactEntry_eq_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformEventualExactEntry_eq_half

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformExactLevelOccupationTotal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_uniformExactLevelOccupationTotal_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_unary_uniformFixedTarget_runtimeMean_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_unary_uniformFixedTarget_runtimeMean_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_oneBitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_oneBitMass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_lowestMaskEvent_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_lowestMaskEvent_mass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_oneBitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_oneBitMass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_lowestMaskEvent_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_lowestMaskEvent_mass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_uniformFixedTarget_runtimeMean_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.shiftedBitLaw_uniformFixedTarget_runtimeMean_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.fastBitNormalizer

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_oneBitMass_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_oneBitMass_pos

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_lowestMaskEvent_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_lowestMaskEvent_mass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_uniformFixedTarget_runtimeMean_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.fastBitLaw_uniformFixedTarget_runtimeMean_eq

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_RLS_uniformFixedTarget_runtimeMean_eq_closedForm

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.leadingOnes_bit_uniformFixedTarget_runtimeMean_eq_closedForm

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.resamplingBitLaw_uniformFixedTarget_runtimeMean_eq_closedForm

/-- info: 'ECRuntime.independentBitMask_jointCard_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.independentBitMask_jointCard_sum

/-- info: 'ECRuntime.oneCoordinateSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.oneCoordinateSet

/-- info: 'ECRuntime.oneCoordinateSet_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.oneCoordinateSet_card

/-- info: 'ECRuntime.minOneMax_maskProgress_eq_subsetLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_maskProgress_eq_subsetLoss

/-- info: 'ECRuntime.minOneMax_expectedHarmonicProgress_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedHarmonicProgress_le

/-- info: 'ECRuntime.minOneMax_source_harmonicDrift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_source_harmonicDrift_le

/-- info: 'ECRuntime.finiteCount_expectation_mono_of_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.finiteCount_expectation_mono_of_cdf

/-- info: 'ECRuntime.minOneMax_source_cappedHarmonicDrift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_source_cappedHarmonicDrift_le

/-- info: 'ECRuntime.uniformBitString_sourceResidual_badMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.uniformBitString_sourceResidual_badMass_le

/-- info: 'ECRuntime.oneMax_source_uniformFixedTarget_runtimeMean_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.oneMax_source_uniformFixedTarget_runtimeMean_lower

/-- info: 'ECRuntime.MuPlusOne.Population' does not depend on any axioms -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.Population

/-- info: 'ECRuntime.MuPlusOne.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.best

/-- info: 'ECRuntime.MuPlusOne.bestMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.bestMultiplicity

/-- info: 'ECRuntime.MuPlusOne.replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.replace

/-- info: 'ECRuntime.MuPlusOne.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.transition

/-- info: 'ECRuntime.MuPlusOne.transition_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.transition_stochastic

/-- info: 'ECRuntime.MuPlusOne.transition_no_best_decrease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.transition_no_best_decrease

/-- info: 'ECRuntime.MuPlusOne.cloneMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.cloneMass_lower

/-- info: 'ECRuntime.MuPlusOne.improvementMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.improvementMass_lower

/-- info: 'ECRuntime.MuPlusOne.WorstParentPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.WorstParentPolicy

/-- info: 'ECRuntime.MuPlusOne.WorstParentPolicy.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.WorstParentPolicy.weight

/-- info: 'ECRuntime.MuPlusOne.WorstParentPolicy.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.WorstParentPolicy.nonneg

/-- info: 'ECRuntime.MuPlusOne.WorstParentPolicy.sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.WorstParentPolicy.sum_eq_one

/-- info: 'ECRuntime.MuPlusOne.WorstParentPolicy.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.WorstParentPolicy.support

/-- info: 'ECRuntime.MuPlusOne.uniformWorstParentPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.uniformWorstParentPolicy

/-- info: 'ECRuntime.MuPlusOne.policyTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition

/-- info: 'ECRuntime.MuPlusOne.policyTransition_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_stochastic

/-- info: 'ECRuntime.MuPlusOne.policyTransition_no_best_decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_no_best_decrease

/-- info: 'ECRuntime.MuPlusOne.policyTransition_no_flatBest_multiplicity_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_no_flatBest_multiplicity_decrease

/-- info: 'ECRuntime.MuPlusOne.policyTransition_cloneMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_cloneMass_lower

/-- info: 'ECRuntime.MuPlusOne.policyTransition_improvementMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_improvementMass_lower

/-- info: 'ECRuntime.MuPlusOne.policyTransition_runtimeSup_le_phaseSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_runtimeSup_le_phaseSum

/-- info: 'ECRuntime.MuPlusOne.optimizedTakeover_sum_le_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.optimizedTakeover_sum_le_log

/-- info: 'ECRuntime.MuPlusOne.optimizedWaiting_sum_le_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.optimizedWaiting_sum_le_harmonic

/-- info: 'ECRuntime.MuPlusOne.policyTransition_source_evaluationBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MuPlusOne.policyTransition_source_evaluationBound

/-- info: 'ECRuntime.minOneMax_largeJumpProbability_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_largeJumpProbability_le

/-- info: 'ECRuntime.minOneMax_weightedLargeJumpProbability_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_weightedLargeJumpProbability_le

/-- info: 'ECRuntime.log_div_le_half_scaled_harmonicGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.log_div_le_half_scaled_harmonicGap

/-- info: 'ECRuntime.hasDerivAt_sourceOneMaxPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.hasDerivAt_sourceOneMaxPotential

/-- info: 'ECRuntime.sourceOneMaxPotential_goodJump_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.sourceOneMaxPotential_goodJump_le

/-- info: 'ECRuntime.sourceOneMax_clippedPotential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.sourceOneMax_clippedPotential_bounds

/-- info: 'ECRuntime.minOneMax_expectedClippedPotentialProgress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedClippedPotentialProgress_le

/-- info: 'ECRuntime.minOneMax_expectedClippedPotentialProgress_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedClippedPotentialProgress_le_sharp

/-- info: 'ECRuntime.minOneMax_expectedClippedPotentialProgress_le_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedClippedPotentialProgress_le_global

/-- info: 'ECRuntime.oneMax_source_T16_uniformRuntimeMean_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.oneMax_source_T16_uniformRuntimeMean_lower

/-- info: 'ECRuntime.adapted_stopped_conditionalDrift_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_stopped_conditionalDrift_identity

/-- info: 'ECRuntime.adapted_stopped_conditionalDrift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_stopped_conditionalDrift_bounds

/-- info: 'ECRuntime.adapted_firstHit_conditionalRuntime_le_extendedBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_conditionalRuntime_le_extendedBudget

/-- info: 'ECRuntime.adapted_firstHit_conditionalRuntime_le_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_conditionalRuntime_le_residual

/-- info: 'ECRuntime.adapted_firstHit_conditionalAbsoluteVariation_le_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_conditionalAbsoluteVariation_le_clock

/-- info: 'ECRuntime.adapted_firstHit_variation_integrable_on_clockSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_variation_integrable_on_clockSlice

/-- info: 'ECRuntime.adapted_firstHit_stoppedResidual_dominated_on_clockSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_stoppedResidual_dominated_on_clockSlice

/-- info: 'ECRuntime.adapted_firstHit_maskedSteps_integrable_and_finiteDrift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_maskedSteps_integrable_and_finiteDrift

/-- info: 'ECRuntime.adapted_firstHit_conditionalRuntime_ge_extendedBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_conditionalRuntime_ge_extendedBudget

/-- info: 'ECRuntime.adapted_strictFirstHit_multiplicative_conditionalRuntime_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_strictFirstHit_multiplicative_conditionalRuntime_upper

/-- info: 'ECRuntime.thresholdLogPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.thresholdLogPotential

/-- info: 'ECRuntime.thresholdIntegralPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.thresholdIntegralPotential

/-- info: 'ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_upper

/-- info: 'ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_overshoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_overshoot

/-- info: 'ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.adapted_strictFirstHit_variable_conditionalRuntime_residual

/-- info: 'ECRuntime.edgeSubsetGraph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubsetGraph

/-- info: 'ECRuntime.edgeSubsetFitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubsetFitness

/-- info: 'ECRuntime.edgeSubset_selected_components_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_selected_components_le

/-- info: 'ECRuntime.edgeSubset_selected_singleton_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_selected_singleton_bridge

/-- info: 'ECRuntime.edgeSubset_components_le_useful_card_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_components_le_useful_card_add_one

/-- info: 'ECRuntime.edgeSubset_transition_component_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_transition_component_drift

/-- info: 'ECRuntime.edgeSubset_fixedTarget_runtimeSup_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_fixedTarget_runtimeSup_upper

/-- info: 'ECRuntime.edgeSubset_uniform_fixedTarget_runtimeMean_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_uniform_fixedTarget_runtimeMean_upper

/-- info: 'ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual

/-- info: 'ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos

/-- info: 'ECRuntime.adapted_fitnessLevels_conditionalRuntime_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_fitnessLevels_conditionalRuntime_upper

/-- info: 'ECRuntime.fitnessLevels_initialMean_le_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.fitnessLevels_initialMean_le_total

/-- info: 'ECRuntime.refinedFitnessLevels_potential_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.refinedFitnessLevels_potential_certificate

/-- info: 'ECRuntime.adapted_refinedFitnessLevels_conditionalRuntime_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_refinedFitnessLevels_conditionalRuntime_upper

/-- info: 'ECRuntime.adapted_firstHit_conditionalRuntime_ge_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.adapted_firstHit_conditionalRuntime_ge_threshold

/-- info: 'ECRuntime.edgeSubset_cyclic_exists_accepted_singleton_deletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_cyclic_exists_accepted_singleton_deletion

/-- info: 'ECRuntime.edgeSubset_exists_tree_with_extra_deletion_surplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_tree_with_extra_deletion_surplus

/-- info: 'ECRuntime.edgeSubset_tree_exists_pair_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_tree_exists_pair_exchange

/-- info: 'ECRuntime.edgeSubset_selected_connected_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_selected_connected_cost_le

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight

/-- info: 'ECRuntime.edgeSubset_selected_tree_of_zero_or_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_selected_tree_of_zero_or_pair

/-- info: 'ECRuntime.edgeSubset_exists_minimum_connected_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_minimum_connected_tree

/-- info: 'ECRuntime.edgeSubset_twoBit_finiteHorizon_tree_target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_finiteHorizon_tree_target_eq

/-- info: 'ECRuntime.edgeSubset_twoBit_runtimeSup_tree_target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_runtimeSup_tree_target_eq

/-- info: 'ECRuntime.tree_exchange_neighborhood_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.tree_exchange_neighborhood_card_le

/-- info: 'ECRuntime.tree_exists_injective_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.tree_exists_injective_exchange

/-- info: 'ECRuntime.edgeSubset_tree_exists_injective_pair_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_tree_exists_injective_pair_exchange

/-- info: 'ECRuntime.edgeSubset_tree_exists_covering_selected_pair_gains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_tree_exists_covering_selected_pair_gains

/-- info: 'ECRuntime.edgeSubset_twoBit_weight_drift_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_weight_drift_ge

/-- info: 'ECRuntime.edgeSubset_pair_raw_query_target_iff_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_pair_raw_query_target_iff_selected

/-- info: 'ECRuntime.edgeSubset_exists_minimum_tree_attainable_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_minimum_tree_attainable_thresholds

/-- info: 'ECRuntime.edgeSubset_twoBit_exists_tree_runtime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_exists_tree_runtime_bound

/-- info: 'ECRuntime.edgeSubset_twoBit_queryTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_queryTransition

/-- info: 'ECRuntime.edgeSubset_twoBit_queryTransition_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_queryTransition_stochastic

/-- info: 'ECRuntime.edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq

/-- info: 'ECRuntime.edgeSubset_twoBit_rawQuery_evaluationMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_rawQuery_evaluationMean_eq

/-- info: 'ECRuntime.edgeSubset_exists_initial_weight_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_initial_weight_envelope

/-- info: 'ECRuntime.edgeSubset_twoBit_integer_query_runtime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoBit_integer_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_connected_exists_covering_selected_gains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_connected_exists_covering_selected_gains

/-- info: 'ECRuntime.edgeSubset_connected_weight_drift_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_connected_weight_drift_ge

/-- info: 'ECRuntime.edgeSubset_exists_connected_optimum_target_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_connected_optimum_target_gaps

/-- info: 'ECRuntime.edgeSubset_exists_connected_runtime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_connected_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_exists_connected_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_exists_connected_runtime_bound

/-- info: 'ECRuntime.edgeSubset_queryTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_queryTransition

/-- info: 'ECRuntime.edgeSubset_queryTransition_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_queryTransition_stochastic

/-- info: 'ECRuntime.edgeSubset_exists_optimum_query_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_optimum_query_clock

/-- info: 'ECRuntime.edgeSubset_independent_exists_query_runtime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_exists_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_integer_query_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_integer_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_integer_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_integer_physical_runtime_bound

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities

/-- info: 'ECRuntime.edgeSubset_selected_tree_of_small_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_selected_tree_of_small_dimension

/-- info: 'ECRuntime.edgeSubset_tree_weight_drift_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_tree_weight_drift_ge

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_integer_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_integer_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_query_runtime_le_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_query_runtime_le_selected

/-- info: 'ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_singleton

/-- info: 'ECRuntime.edgeSubset_thresholdPotential_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_thresholdPotential_scalar

/-- info: 'ECRuntime.edgeSubset_exists_integer_threshold_potential_drift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_integer_threshold_potential_drift

/-- info: 'ECRuntime.edgeSubset_integer_threshold_query_runtime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_integer_threshold_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_integer_threshold_query_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_integer_threshold_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_exists_positive_tree_return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_positive_tree_return_bound

/-- info: 'ECRuntime.edgeSubset_exists_zeroToTwo_tree_operator_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_zeroToTwo_tree_operator_surplus

/-- info: 'ECRuntime.edgeSubset_cyclic_selected_contains_improving_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_cyclic_selected_contains_improving_pair

/-- info: 'ECRuntime.edgeSubset_connected_weight_drift_ge_deletable_surplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_connected_weight_drift_ge_deletable_surplus

/-- info: 'ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_three_singletons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_cyclic_integer_weight_drift_ge_three_singletons

/-- info: 'ECRuntime.edgeSubset_integer_three_singleton_threshold_query_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_integer_three_singleton_threshold_query_runtime_bound

/-- info: 'ECRuntime.edgeSubset_integer_three_singleton_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_integer_three_singleton_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_three_singleton_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_three_singleton_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_positiveTreeReturnBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_positiveTreeReturnBudget

/-- info: 'ECRuntime.edgeSubset_exists_attained_tree_return_budget_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_attained_tree_return_budget_comparison

/-- info: 'ECRuntime.edgeSubset_standard_oneHeavy_tree_return_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_standard_oneHeavy_tree_return_charge

/-- info: 'ECRuntime.edgeSubset_standard_oneHeavy_physical_runtime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_standard_oneHeavy_physical_runtime_bound

/-- info: 'ECRuntime.edgeSubset_connected_removable_added_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_connected_removable_added_card

/-- info: 'ECRuntime.edgeSubset_connected_capped_added_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_connected_capped_added_moment_le

/-- info: 'ECRuntime.edgeSubset_twoLevelCleanupPotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoLevelCleanupPotential

/-- info: 'ECRuntime.edgeSubset_twoLevel_heavy_decrease_channel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoLevel_heavy_decrease_channel_nonneg

/-- info: 'ECRuntime.edgeSubset_twoLevel_nonbridge_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_twoLevel_nonbridge_reservation

/-- info: 'ECRuntime.edgeSubset_independent_twoLevel_cleanup_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_independent_twoLevel_cleanup_drift

/-- info: 'ECRuntime.edgeSubset_zeroToTwo_twoLevel_cleanup_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_zeroToTwo_twoLevel_cleanup_drift

/-- info: 'ECRuntime.edgeSubset_standard_twoLevel_tree_cleanup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_standard_twoLevel_tree_cleanup_bound

/-- info: 'ECRuntime.edgeSubset_exists_double_exchange_pair_gain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_double_exchange_pair_gain_bound

/-- info: 'ECRuntime.edgeSubset_exists_pair_log_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_exists_pair_log_surplus

/-- info: 'ECRuntime.edgeSubset_positiveTreeReturnBudget_occupation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.edgeSubset_positiveTreeReturnBudget_occupation_identity

end ECRuntimeTest
