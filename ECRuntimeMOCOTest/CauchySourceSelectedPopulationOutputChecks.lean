import ECRuntimeMOCO.CauchySourceSelectedPopulationOutput

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory
#check @epSourceSelectedPopulationOutput
#check @epSourceSelectedPopulationOutput_measurable
#check @epSourceCEPSelectedPopulationOutputLaw
#check @epSourceFEPSelectedPopulationOutputLaw
#check @epSourceCEPSelectedPopulationOutputLaw_probability
#check @epSourceFEPSelectedPopulationOutputLaw_probability

example (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPSelectedPopulationOutputLaw
      k q d hadmissible objective hobjective parents sigma) :=
  epSourceCEPSelectedPopulationOutputLaw_probability
    k q d hadmissible objective hobjective parents sigma

example (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPSelectedPopulationOutputLaw
      k q d hadmissible objective hobjective parents sigma) :=
  epSourceFEPSelectedPopulationOutputLaw_probability
    k q d hadmissible objective hobjective parents sigma
end ECRuntimeMOCOTest
