import ECRuntimeMOCO.OneMinMaxProjectedWholeChoiceRow

namespace ECRuntimeMOCOTest
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : ECRuntimeMOCO.oneMinMaxWeightUnique p)
    (hq : ECRuntimeMOCO.oneMinMaxWeightUnique q)
    (hweights : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q)
    (nextWeights : Finset Nat) :
    ECRuntimeMOCO.oneMinMaxProjectedWholeChoiceRow p nextWeights =
    ECRuntimeMOCO.oneMinMaxProjectedWholeChoiceRow q nextWeights :=
  ECRuntimeMOCO.oneMinMax_projectedWholeChoiceRow_eq p q hp hq hweights nextWeights
end ECRuntimeMOCOTest
