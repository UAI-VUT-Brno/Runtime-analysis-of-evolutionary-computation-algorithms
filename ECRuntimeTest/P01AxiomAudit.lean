import ECRuntime.LeadingOnesFiniteStationaryRate
import ECRuntime.LeadingOnesOptimalRate
import ECRuntime.AdaptiveLeadingOnesSourceRecurrence
import ECRuntime.AdaptiveLeadingOnesJointSuffix
import ECRuntime.AdaptiveLeadingOnesScoreFiberRuntime
import ECRuntime.AdaptiveLeadingOnesScoreFiberEntry
import ECRuntime.LeadingOnesOptimalAdaptiveAsymptotics
import ECRuntime.LeadingOnesOptimalAdaptiveSchedule

/-! Transitive axiom guards for P01. Moved verbatim from the combined
statement-pin module to match the baseline checker; no checks are duplicated. -/

namespace ECRuntimeTest

/-- info: 'ECRuntime.leadingOnesAdaptive_boundaryRuntime_ne_top_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_boundaryRuntime_ne_top_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_eventuallyCrossesBoundary_ae_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_eventuallyCrossesBoundary_ae_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_firstCrossingTotal_eq_one_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_firstCrossingTotal_eq_one_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_eventualExactEntry_half_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_eventualExactEntry_half_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry

/-- info: 'ECRuntime.leadingOnesAdaptive_levelResidenceGeometricSeries_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_levelResidenceGeometricSeries_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence

/-- info: 'ECRuntime.leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence

/-- info: 'ECRuntime.leadingOnesAdaptive_uniformOccupation_eq_halfResidence_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_uniformOccupation_eq_halfResidence_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass

/-- info: 'ECRuntime.leadingOnesAdaptive_locallyOptimal_exitMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_locallyOptimal_exitMass_pos

/-- info: 'ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_boundaryRuntime_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_boundaryRuntime_ne_top

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_firstCrossingTotal_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_firstCrossingTotal_eq_one

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_uniformTrueFirstVisitMass_eq_eventualExactEntry

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_uniformExactLevelOccupation_eq_entryResidence

/-- info: 'ECRuntime.proposed_leadingOnesAdaptive_uniformRuntime_eq_halfExitSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.proposed_leadingOnesAdaptive_uniformRuntime_eq_halfExitSum

/-- info: 'ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_normalized_tendsto

/-- info: 'ECRuntime.leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal

/-- info: 'ECRuntime.leadingOnesAdaptive_optimalCoefficient_lt_fixedRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimalCoefficient_lt_fixedRate

/-- info: 'ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_eventually_lt_fixedScale

/-- info: 'ECRuntime.leadingOnesAdaptive_optimalCoefficient_numerical_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimalCoefficient_numerical_enclosure

/-- info: 'ECRuntime.leadingOnes_fixedRate_optimum_numerical_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_optimum_numerical_enclosure

/-- info: 'ECRuntime.leadingOnes_fixedRate_optimum_relativeImprovement_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_optimum_relativeImprovement_bounds

/-- info: 'ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_optimal_uniformRuntime_finite_bounds

/-- info: 'ECRuntime.leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_optimalAdaptive_relativeImprovement_rounds_twelve

/-- info: 'ECRuntime.leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half

/-- info: 'ECRuntime.adaptiveFirstCrossing_fixedInitial_tsum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.adaptiveFirstCrossing_fixedInitial_tsum_one

/-- info: 'ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_eq

/-- info: 'ECRuntime.leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint

/-- info: 'ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECRuntime.leadingOnesAdaptive_scoreFiber_runtime_recurrence

/-- info: 'ECRuntime.leadingOnes_fixedRate_finite_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_finite_hasDerivAt

/-- info: 'ECRuntime.leadingOnes_fixedRate_finite_stationary_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_finite_stationary_exists

/-- info: 'ECRuntime.leadingOnes_fixedRate_finite_unique_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_finite_unique_minimum

/-- info: 'ECRuntime.leadingOnes_fixedRate_finite_optima_scaled_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_finite_optima_scaled_tendsto

/-- info: 'ECRuntime.leadingOnes_fixedRate_source_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_source_precision

/-- info: 'ECRuntime.leadingOnes_fixedRate_finite_optimalCost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_fixedRate_finite_optimalCost_tendsto

/-- info: 'ECRuntime.leadingOnes_uniform_formula_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ECRuntime.leadingOnes_uniform_formula_geometric

end ECRuntimeTest
