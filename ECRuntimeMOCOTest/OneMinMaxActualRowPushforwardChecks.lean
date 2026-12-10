import ECRuntimeMOCO.OneMinMaxActualRowPushforward

namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    ECRuntimeMOCO.oneMinMaxActualProjectedTransition population nextWeights =
      ∑ parent ∈ population, ∑ i : Fin n,
        if ECRuntimeMOCO.representedWeights
          (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax population
            (ECRuntimeMOCO.oneBitOffspring parent i)) = nextWeights then
          1 / ((population.card : Real) * (n : Real)) else 0 :=
  ECRuntimeMOCO.oneMinMax_actualProjectedTransition_eq_choiceMass
    population nextWeights
end ECRuntimeMOCOTest
