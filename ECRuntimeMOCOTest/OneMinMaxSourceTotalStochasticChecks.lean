import ECRuntimeMOCO.OneMinMaxSourceTotalStochastic
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxSourceTotalTransition
#check @oneMinMaxSourceTotalTransition_stochastic
#check @oneMinMaxSourceTotalTransition_valid_row
#check @oneMinMax_sourceTransitionWeight_positive_preserves_weightUnique
#check @oneMinMaxSourceTotalTransition_preserves_weightUnique
example {n : Nat} :
    ECRuntime.IsStochastic (oneMinMaxSourceTotalTransition (n := n)) :=
  oneMinMaxSourceTotalTransition_stochastic
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique p)
    (h : oneMinMaxSourceTotalTransition p q ≠ 0) :
    oneMinMaxWeightUnique q :=
  oneMinMaxSourceTotalTransition_preserves_weightUnique p q hunique h
end ECRuntimeMOCOTest
