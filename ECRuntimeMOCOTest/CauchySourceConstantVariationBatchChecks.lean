import ECRuntimeMOCO.CauchySourceConstantVariationBatch
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory
#check @epSourceCEPIndividualLaw
#check @epSourceFEPIndividualLaw
#check @epSourceCEPBatchLaw
#check @epSourceFEPBatchLaw
#check @epSourceCEPIndividualLaw_probability
#check @epSourceFEPIndividualLaw_probability
#check @epSourceCEPBatchLaw_probability
#check @epSourceFEPBatchLaw_probability
example (k d : Nat) (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPBatchLaw k d parents sigma) :=
  epSourceCEPBatchLaw_probability k d parents sigma
example (k d : Nat) (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPBatchLaw k d parents sigma) :=
  epSourceFEPBatchLaw_probability k d parents sigma
end ECRuntimeMOCOTest
