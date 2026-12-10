import ECRuntimeMOCO.OneMinMaxActualProjectedLumpability

namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    ECRuntimeMOCO.oneMinMaxActualProjectedTransition population nextWeights =
      ECRuntimeMOCO.oneMinMaxProjectedWholeChoiceRow population nextWeights :=
  ECRuntimeMOCO.oneMinMax_actualProjectedTransition_eq_wholeChoiceRow
    population nextWeights

example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : ECRuntimeMOCO.oneMinMaxWeightUnique p)
    (hq : ECRuntimeMOCO.oneMinMaxWeightUnique q)
    (hweights : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q)
    (nextWeights : Finset Nat) :
    ECRuntimeMOCO.oneMinMaxActualProjectedTransition p nextWeights =
      ECRuntimeMOCO.oneMinMaxActualProjectedTransition q nextWeights :=
  ECRuntimeMOCO.oneMinMax_actualProjectedTransition_eq_of_weightUnique
    p q hp hq hweights nextWeights
end ECRuntimeMOCOTest
