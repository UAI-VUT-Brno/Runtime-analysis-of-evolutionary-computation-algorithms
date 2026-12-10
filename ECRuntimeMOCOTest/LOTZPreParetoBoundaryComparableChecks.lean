import ECRuntimeMOCO.LOTZPreParetoBoundaryComparable
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 + (ECRuntimeMOCO.lotz parent).2 < n) :
    ECRuntimeMOCO.weakDominates (ECRuntimeMOCO.lotz parent)
      (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i)) ∨
    ECRuntimeMOCO.weakDominates
      (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i))
      (ECRuntimeMOCO.lotz parent) :=
  ECRuntimeMOCO.lotz_prePareto_all_oneBit_comparable parent i hpre
end ECRuntimeMOCOTest
