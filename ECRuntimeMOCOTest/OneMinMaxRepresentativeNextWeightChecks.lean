import ECRuntimeMOCO.OneMinMaxRepresentativeNextWeight

namespace ECRuntimeMOCOTest

example {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y)
    (targetWeight : Nat) :
    (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (ECRuntimeMOCO.oneBitOffspring x i) = targetWeight)).card =
    (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (ECRuntimeMOCO.oneBitOffspring y i) = targetWeight)).card :=
  ECRuntimeMOCO.oneMinMax_equalWeight_oneBitTargetCount x y heq targetWeight

end ECRuntimeMOCOTest
