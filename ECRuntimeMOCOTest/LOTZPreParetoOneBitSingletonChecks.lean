import ECRuntimeMOCO.LOTZPreParetoOneBitSingleton
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n) :
    (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.lotz
      ({parent} : Finset (ECRuntime.BitString n))
      (ECRuntimeMOCO.oneBitOffspring parent i)).card = 1 :=
  ECRuntimeMOCO.lotz_prePareto_oneBit_select_singleton parent i hpre
end ECRuntimeMOCOTest
