import ECRuntimeMOCO.OneMinMaxProjectedStepSupport
namespace ECRuntimeMOCOTest
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (heq : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q)
    (parent : ECRuntime.BitString n) (hp : parent ∈ p) (i : Fin n) :
    ∃ other ∈ q, ∃ j : Fin n,
      ECRuntimeMOCO.representedWeights
        (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax p
          (ECRuntimeMOCO.oneBitOffspring parent i)) =
      ECRuntimeMOCO.representedWeights
        (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax q
          (ECRuntimeMOCO.oneBitOffspring other j)) :=
  ECRuntimeMOCO.oneMinMax_projectedStep_support_transfer
    p q heq parent hp i
end ECRuntimeMOCOTest
