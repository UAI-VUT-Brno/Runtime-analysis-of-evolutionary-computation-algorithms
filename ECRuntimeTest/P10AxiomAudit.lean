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

/-! Transitive axiom guards for P10. Moved verbatim from the combined
statement-pin module to match the baseline checker; no checks are duplicated. -/

namespace ECRuntimeTest

/-- info: 'ECRuntime.independentBitMask_forcedFlipMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.independentBitMask_forcedFlipMass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_pairFlipMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_pairFlipMass

/-- info: 'ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_secondFactorialRadiusMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.StaticUnaryUnbiasedMutation.independentBitLaw_secondFactorialRadiusMoment

/-- info: 'ECRuntime.wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.wittMutation_runtimeSup_eventually_le_sharpUpper_all_fixed_scales

/-- info: 'ECRuntime.independentBitMutation_oneCount_cdf_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.independentBitMutation_oneCount_cdf_antitone

/-- info: 'ECRuntime.MutationHistoryParentPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MutationHistoryParentPolicy

/-- info: 'ECRuntime.MutationHistoryParentPolicy.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MutationHistoryParentPolicy.weight

/-- info: 'ECRuntime.MutationHistoryParentPolicy.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MutationHistoryParentPolicy.nonneg

/-- info: 'ECRuntime.MutationHistoryParentPolicy.sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.MutationHistoryParentPolicy.sum_eq_one

/-- info: 'ECRuntime.historyMutationOffspringWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationOffspringWeight

/-- info: 'ECRuntime.historyMutationOffspringWeight_isProbabilityRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationOffspringWeight_isProbabilityRow

/-- info: 'ECRuntime.historyMinimumCountIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMinimumCountIndex

/-- info: 'ECRuntime.historyMinimumCountIndex_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMinimumCountIndex_minimal

/-- info: 'ECRuntime.historySelectedMutation_oneCount_cdf_le_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historySelectedMutation_oneCount_cdf_le_minimum

/-- info: 'ECRuntime.minOneMaxSurvival' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival

/-- info: 'ECRuntime.historyMutationAvoidance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationAvoidance

/-- info: 'ECRuntime.minOneMaxSurvival_count_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival_count_mono

/-- info: 'ECRuntime.minOneMaxSurvival_le_historyMutationAvoidance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival_le_historyMutationAvoidance

/-- info: 'ECRuntime.historyMutationQueryKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationQueryKernel

/-- info: 'ECRuntime.historyMutationQueryKernel_isMarkov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationQueryKernel_isMarkov

/-- info: 'ECRuntime.historyMutationTrajectoryMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectoryMeasure

/-- info: 'ECRuntime.historyMutationTrajectoryMeasure_isProbability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectoryMeasure_isProbability

/-- info: 'ECRuntime.historyMutationAvoidanceEvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationAvoidanceEvent

/-- info: 'ECRuntime.measurableSet_historyMutationAvoidanceEvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.measurableSet_historyMutationAvoidanceEvent

/-- info: 'ECRuntime.historyMutationTrajectoryMeasure_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectoryMeasure_avoidance

/-- info: 'ECRuntime.minOneMaxSurvival_le_historyMutationTrajectory_avoidance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival_le_historyMutationTrajectory_avoidance

/-- info: 'ECRuntime.minimumCountHistoryPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minimumCountHistoryPolicy

/-- info: 'ECRuntime.historyMutationAvoidance_minimumCountPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationAvoidance_minimumCountPolicy

/-- info: 'ECRuntime.uniformHistoryMutationTrajectoryMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTrajectoryMeasure

/-- info: 'ECRuntime.uniformHistoryMutationTrajectoryMeasure_isProbability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTrajectoryMeasure_isProbability

/-- info: 'ECRuntime.uniformHistoryMutationTrajectory_avoidance_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTrajectory_avoidance_comparison

/-- info: 'ECRuntime.minOneMax_selected_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_selected_count

/-- info: 'ECRuntime.minOneMaxSurvival_succ_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival_succ_mask

/-- info: 'ECRuntime.historyMinimumCount_snoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMinimumCount_snoc

/-- info: 'ECRuntime.bitStringXor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ECRuntime.bitStringXor

/-- info: 'ECRuntime.xorHistoryMutationPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.xorHistoryMutationPolicy

/-- info: 'ECRuntime.historyMutationOffspringWeight_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationOffspringWeight_xor

/-- info: 'ECRuntime.historyMutationTargetAvoidanceEvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTargetAvoidanceEvent

/-- info: 'ECRuntime.historyMutationTrajectory_avoidance_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectory_avoidance_xor

/-- info: 'ECRuntime.uniformHistoryMutationTrajectory_arbitraryTarget_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTrajectory_arbitraryTarget_comparison

/-- info: 'ECRuntime.historyMutationTargetEvaluationCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTargetEvaluationCount

/-- info: 'ECRuntime.historyMutationTargetEvaluationCount_eq_find' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTargetEvaluationCount_eq_find

/-- info: 'ECRuntime.measurable_historyMutationTargetEvaluationCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.measurable_historyMutationTargetEvaluationCount

/-- info: 'ECRuntime.isNatOrTopValued_historyMutationTargetEvaluationCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.isNatOrTopValued_historyMutationTargetEvaluationCount

/-- info: 'ECRuntime.runtimeTailEvent_historyMutationTargetEvaluationCount_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.runtimeTailEvent_historyMutationTargetEvaluationCount_succ

/-- info: 'ECRuntime.uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated

/-- info: 'ECRuntime.historyMutationTrajectoryMeasure_map_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectoryMeasure_map_prefix

/-- info: 'ECRuntime.historyMutationTrajectoryMeasure_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationTrajectoryMeasure_step

/-- info: 'ECRuntime.mutationPositivePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationPositivePrefix

/-- info: 'ECRuntime.measurable_historyMutationTargetQueryIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.measurable_historyMutationTargetQueryIndex

/-- info: 'ECRuntime.uniformHistoryMutationTargetQueryIndex_stochasticallyDominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMutationTargetQueryIndex_stochasticallyDominated

/-- info: 'ECRuntime.independentBitMask_mixedSubsetMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.independentBitMask_mixedSubsetMoment

/-- info: 'ECRuntime.minOneMax_expectedProgress_le_witt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedProgress_le_witt

/-- info: 'ECRuntime.independentBitMask_card_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.independentBitMask_card_tail_le

/-- info: 'ECRuntime.minOneMax_largeDecrease_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_largeDecrease_mass_le

/-- info: 'ECRuntime.minOneMax_largeDecrease_eventually_le_rateFailurePower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_largeDecrease_eventually_le_rateFailurePower

/-- info: 'ECRuntime.minOneMax_expectedProgress_le_uniformRelative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMax_expectedProgress_le_uniformRelative

/-- info: 'ECRuntime.minOneMaxSourceLogPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSourceLogPotential

/-- info: 'ECRuntime.minOneMaxSourceLogPotential_eventual_drift_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSourceLogPotential_eventual_drift_cap

/-- info: 'ECRuntime.minOneMaxSourceLogPotential_eventual_runtimeLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSourceLogPotential_eventual_runtimeLower

/-- info: 'ECRuntime.minOneMaxSourceInterval_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSourceInterval_eventual

/-- info: 'ECRuntime.oneCount_zero_iff_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.oneCount_zero_iff_point

/-- info: 'ECRuntime.minOneMaxSource_highStart_eventual_runtimeLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSource_highStart_eventual_runtimeLower

/-- info: 'ECRuntime.binomial_upperTail_le_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.binomial_upperTail_le_gaussian

/-- info: 'ECRuntime.uniformHistoryMinimumCount_lowerTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMinimumCount_lowerTail_le

/-- info: 'ECRuntime.uniformHistoryMinimumCount_source_lowerTail_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.uniformHistoryMinimumCount_source_lowerTail_tendsto

/-- info: 'ECRuntime.minOneMaxSource_uniformInitialization_eventual_runtimeLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSource_uniformInitialization_eventual_runtimeLower

/-- info: 'ECRuntime.finiteLevelSurvival_level_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.finiteLevelSurvival_level_congr

/-- info: 'ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_meanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_meanLower

/-- info: 'ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_normalizedLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSource_initializedQueryIndex_eventual_normalizedLower

/-- info: 'ECRuntime.mutationBased_fixedScale_eventual_queryMeanLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.mutationBased_fixedScale_eventual_queryMeanLower

/-- info: 'ECRuntime.mutationBased_substandard_eventual_queryMeanLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_substandard_eventual_queryMeanLower

/-- info: 'ECRuntime.mutationBased_superstandard_smallRate_eventual_queryMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_superstandard_smallRate_eventual_queryMeanLower

/-- info: 'ECRuntime.historyMutationOffspringWeight_target_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutationOffspringWeight_target_le

/-- info: 'ECRuntime.uniformTuple_coordinate_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.uniformTuple_coordinate_mean

/-- info: 'ECRuntime.mutationBased_uniformInitialization_finite_avoidance_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_uniformInitialization_finite_avoidance_lower

/-- info: 'ECRuntime.mutationBased_largeRate_eventual_queryMeanLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_largeRate_eventual_queryMeanLower

/-- info: 'ECRuntime.mutationBased_superstandard_eventual_queryMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_superstandard_eventual_queryMeanLower

/-- info: 'ECRuntime.mutationBased_largeRate_eventual_queryTailLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.mutationBased_largeRate_eventual_queryTailLower

/-- info: 'ECRuntime.historyMutation_uniformInitialization_finite_avoidance_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutation_uniformInitialization_finite_avoidance_lower

/-- info: 'ECRuntime.historyMutation_moderateRate_eventual_queryMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.historyMutation_moderateRate_eventual_queryMeanLower

/-- info: 'ECRuntime.onePlusOne_moderateRate_uniformRuntimeMean_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_moderateRate_uniformRuntimeMean_lower

/-- info: 'ECRuntime.linearFitness_topPrefix_le_imp_oneCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.linearFitness_topPrefix_le_imp_oneCount

/-- info: 'ECRuntime.onePlusOne_uniformPrefix_runtimeMean_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_uniformPrefix_runtimeMean_lower

/-- info: 'ECRuntime.onePlusOne_highRate_uniformRuntimeMean_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_highRate_uniformRuntimeMean_lower

/-- info: 'ECRuntime.onePlusOneTransition_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOneTransition_xor

/-- info: 'ECRuntime.onePlusOne_runtimeSup_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_runtimeSup_xor

/-- info: 'ECRuntime.onePlusOne_uniformRuntimeMean_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_uniformRuntimeMean_xor

/-- info: 'ECRuntime.onePlusOne_uniformLinearRuntimeMean_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_uniformLinearRuntimeMean_abs

/-- info: 'ECRuntime.onePlusOneTransition_add_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOneTransition_add_const

/-- info: 'ECRuntime.onePlusOne_uniformLinearRuntimeMean_permute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_uniformLinearRuntimeMean_permute

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_highRate_uniformRuntimeMean_lower

/-- info: 'ECRuntime.wittAdaptivePotentialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptivePotentialWeight

/-- info: 'ECRuntime.wittAdaptivePotentialWeight_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptivePotentialWeight_geometry

/-- info: 'ECRuntime.wittAdaptivePotential_drift_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptivePotential_drift_lower

/-- info: 'ECRuntime.wittAdaptivePotential_initial_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptivePotential_initial_bounds

/-- info: 'ECRuntime.wittAdaptive_runtimeSup_le_source_b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptive_runtimeSup_le_source_b1

/-- info: 'ECRuntime.wittAdaptive_firstHittingTime_tailMass_le_source_br' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.wittAdaptive_firstHittingTime_tailMass_le_source_br

/-- info: 'ECRuntime.onePlusOne_affine_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_affine_normalization

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_le_source_b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_le_source_b1

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_tailMass_le_source_br

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_firstHittingTime_eventually_le_sharpUpper

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_runtimeSup_eventually_le_sharpUpper

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_polynomial_runtime_and_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_polynomial_runtime_and_tail

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_standard_runtimeSup_le_source_T5_1

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_standard_firstHittingTime_tailMass_le_source_T5_1

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseRate

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_uniformRuntimeMean_ge_inverseSurvival

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_tinyRate_superpolynomial_mean

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_largeRate_superpolynomial_mean

/-- info: 'ECRuntime.minOneMaxSurvival_le_onePlusOne_target_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMaxSurvival_le_onePlusOne_target_survival

/-- info: 'ECRuntime.minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean

/-- info: 'ECRuntime.minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.minimumCountHistoryPolicy_singleInitial_queryMean_eq_uniformRuntime

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_fixedScale_eventual_uniformMeanLower

/-- info: 'ECRuntime.mutationBased_uniformRate_eventual_optimalMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.mutationBased_uniformRate_eventual_optimalMeanLower

/-- info: 'ECRuntime.onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.onePlusOne_nonzeroAffine_uniformRate_eventual_optimalMeanLower

end ECRuntimeTest
