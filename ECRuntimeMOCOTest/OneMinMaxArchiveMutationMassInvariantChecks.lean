import ECRuntimeMOCO.OneMinMaxArchiveMutationMassInvariant

namespace ECRuntimeMOCOTest

example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : ECRuntimeMOCO.oneMinMaxWeightUnique p)
    (hq : ECRuntimeMOCO.oneMinMaxWeightUnique q)
    (hweights : ECRuntimeMOCO.representedWeights p =
      ECRuntimeMOCO.representedWeights q) (targetWeight : Nat) :
    (∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (ECRuntimeMOCO.oneBitOffspring x i) =
        targetWeight)).card) =
    (∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
      ECRuntime.oneCount (ECRuntimeMOCO.oneBitOffspring y j) =
        targetWeight)).card) :=
  ECRuntimeMOCO.oneMinMax_archive_oneBitTargetCount_eq p q hp hq hweights targetWeight

end ECRuntimeMOCOTest
