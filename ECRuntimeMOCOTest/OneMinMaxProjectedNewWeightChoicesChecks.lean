import ECRuntimeMOCO.OneMinMaxProjectedNewWeightChoices
namespace ECRuntimeMOCOTest
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : ECRuntimeMOCO.oneMinMaxWeightUnique p)
    (hq : ECRuntimeMOCO.oneMinMaxWeightUnique q)
    (hweights : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q)
    (target : Nat) (hmissing : target ∉ ECRuntimeMOCO.representedWeights p) :
    (∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
      ECRuntimeMOCO.representedWeights
        (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax p
          (ECRuntimeMOCO.oneBitOffspring x i)) =
      insert target (ECRuntimeMOCO.representedWeights p))).card) =
    (∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
      ECRuntimeMOCO.representedWeights
        (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax q
          (ECRuntimeMOCO.oneBitOffspring y j)) =
      insert target (ECRuntimeMOCO.representedWeights q))).card) :=
  ECRuntimeMOCO.oneMinMax_projectedNewWeightChoiceCount_eq
    p q hp hq hweights target hmissing
end ECRuntimeMOCOTest
