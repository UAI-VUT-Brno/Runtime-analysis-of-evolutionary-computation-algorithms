import ECRuntimeMOCO.OneMinMaxSourceProjectedChoiceRow

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

#check @oneMinMax_sourceProjectedChoiceRow_eq_actual
#check @oneMinMax_sourceStrictSelect_preserves_weightUnique
#check @oneMinMax_sourceProjectedChoiceRow_lumpable

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceProjectedChoiceRow population nextWeights =
      oneMinMaxActualProjectedTransition population nextWeights :=
  oneMinMax_sourceProjectedChoiceRow_eq_actual population nextWeights

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hunique : oneMinMaxWeightUnique population) :
    oneMinMaxWeightUnique (oneMinMaxSourceStrictSelect population child) :=
  oneMinMax_sourceStrictSelect_preserves_weightUnique population child hunique

example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxSourceProjectedChoiceRow p nextWeights =
      oneMinMaxSourceProjectedChoiceRow q nextWeights :=
  oneMinMax_sourceProjectedChoiceRow_lumpable p q hp hq hweights nextWeights

end ECRuntimeMOCOTest
