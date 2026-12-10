import ECRuntimeMOCO.OneMinMaxProjectedNewWeightProbability
namespace ECRuntimeMOCOTest
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : ECRuntimeMOCO.oneMinMaxWeightUnique p)
    (hq : ECRuntimeMOCO.oneMinMaxWeightUnique q)
    (hweights : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q)
    (target : Nat)
    (hmissing : target ∉ ECRuntimeMOCO.representedWeights p) :
    ECRuntimeMOCO.oneMinMaxNewWeightChoiceProbability p target =
      ECRuntimeMOCO.oneMinMaxNewWeightChoiceProbability q target :=
  ECRuntimeMOCO.oneMinMax_newWeightChoiceProbability_eq
    p q hp hq hweights target hmissing
end ECRuntimeMOCOTest
