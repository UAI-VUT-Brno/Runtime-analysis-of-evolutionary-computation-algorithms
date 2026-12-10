import ECRuntimeMOCO.OneMinMaxSourceGenotypeKernel

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

#check @oneMinMax_sourceTransitionWeight_nonneg
#check @oneMinMax_sourceTransitionWeight_row_sum_one
#check @oneMinMax_sourceGenotypeProjectedTransition_eq_choiceRow
#check @oneMinMax_sourceGenotypeProjectedTransition_eq_actual

example {n : Nat} (population next : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxSourceTransitionWeight population next :=
  oneMinMax_sourceTransitionWeight_nonneg population next

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      oneMinMaxSourceTransitionWeight population next) = 1 :=
  oneMinMax_sourceTransitionWeight_row_sum_one population hpop hn

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceGenotypeProjectedTransition population nextWeights =
      oneMinMaxSourceProjectedChoiceRow population nextWeights :=
  oneMinMax_sourceGenotypeProjectedTransition_eq_choiceRow population nextWeights

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceGenotypeProjectedTransition population nextWeights =
      oneMinMaxActualProjectedTransition population nextWeights :=
  oneMinMax_sourceGenotypeProjectedTransition_eq_actual population nextWeights
end ECRuntimeMOCOTest
