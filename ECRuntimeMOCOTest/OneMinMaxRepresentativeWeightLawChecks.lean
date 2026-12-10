import ECRuntimeMOCO.OneMinMaxRepresentativeWeightLaw

namespace ECRuntimeMOCOTest

example {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y) :
    (ECRuntime.zeroPositions x).card = (ECRuntime.zeroPositions y).card ∧
    (ECRuntimeMOCO.oneMinMaxOnePositions x).card =
      (ECRuntimeMOCO.oneMinMaxOnePositions y).card :=
  ECRuntimeMOCO.oneMinMax_equalWeight_mutationDirectionMultiplicity x y heq

example {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y) :
    ((ECRuntime.zeroPositions x).card : Real) / (n : Real) =
      ((ECRuntime.zeroPositions y).card : Real) / (n : Real) ∧
    ((ECRuntimeMOCO.oneMinMaxOnePositions x).card : Real) / (n : Real) =
      ((ECRuntimeMOCO.oneMinMaxOnePositions y).card : Real) / (n : Real) :=
  ECRuntimeMOCO.oneMinMax_equalWeight_mutationDirectionProbability x y heq

end ECRuntimeMOCOTest
