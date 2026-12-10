import ECRuntimeMOCO.CauchySourceJointBatchTournament
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory
#check @epSourceJointBatchTournamentKernel
#check @epSourceJointBatchTournamentKernel_isMarkov
#check @epSourceCEPJointBatchTournamentLaw
#check @epSourceFEPJointBatchTournamentLaw
#check @epSourceCEPJointBatchTournamentLaw_probability
#check @epSourceFEPJointBatchTournamentLaw_probability
example (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPJointBatchTournamentLaw k q d
      hadmissible objective hobjective parents sigma) :=
  epSourceCEPJointBatchTournamentLaw_probability k q d
    hadmissible objective hobjective parents sigma
example (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPJointBatchTournamentLaw k q d
      hadmissible objective hobjective parents sigma) :=
  epSourceFEPJointBatchTournamentLaw_probability k q d
    hadmissible objective hobjective parents sigma
end ECRuntimeMOCOTest
