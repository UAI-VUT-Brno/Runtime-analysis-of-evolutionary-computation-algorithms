import ECRuntimeMOCO.CauchySourceFixedScaleSelectedPopulation
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory ProbabilityTheory
#check @epSourceFixedScaleContestants
#check @epSourceFixedScaleContestants_measurable
#check @epSourceFixedScaleTournamentKernel
#check @epSourceFixedScaleTournamentKernel_isMarkov
#check @epSourceCEPSelectedIndicesLaw
#check @epSourceFEPSelectedIndicesLaw
#check @epSourceCEPSelectedIndicesLaw_probability
#check @epSourceFEPSelectedIndicesLaw_probability
example (k q d : Nat) (h : epTournamentSamplingAdmissible k q)
    (f : RealPoint d → Real) (hf : Measurable f)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure
      (epSourceCEPSelectedIndicesLaw k q d h f hf parents sigma) :=
  epSourceCEPSelectedIndicesLaw_probability k q d h f hf parents sigma
example (k q d : Nat) (h : epTournamentSamplingAdmissible k q)
    (f : RealPoint d → Real) (hf : Measurable f)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure
      (epSourceFEPSelectedIndicesLaw k q d h f hf parents sigma) :=
  epSourceFEPSelectedIndicesLaw_probability k q d h f hf parents sigma
end ECRuntimeMOCOTest
