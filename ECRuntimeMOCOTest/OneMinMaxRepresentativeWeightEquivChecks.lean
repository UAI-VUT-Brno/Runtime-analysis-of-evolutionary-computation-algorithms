import ECRuntimeMOCO.OneMinMaxRepresentativeWeightEquiv
namespace ECRuntimeMOCOTest
noncomputable example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (hunique : ECRuntimeMOCO.oneMinMaxWeightUnique population) :
    {x : ECRuntime.BitString n // x ∈ population} ≃
      {w : Nat // w ∈ ECRuntimeMOCO.representedWeights population} :=
  ECRuntimeMOCO.oneMinMaxRepresentativeWeightEquiv population hunique
end ECRuntimeMOCOTest
