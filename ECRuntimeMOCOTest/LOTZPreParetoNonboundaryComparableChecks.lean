import ECRuntimeMOCO.LOTZPreParetoNonboundaryComparable
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 + (ECRuntimeMOCO.lotz parent).2 < n)
    (hinside : i.val < (ECRuntimeMOCO.lotz parent).1 ∨
      i.rev.val < ECRuntimeMOCO.trailingZeros parent) :
    ECRuntimeMOCO.weakDominates (ECRuntimeMOCO.lotz parent)
       (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i)) ∨
    ECRuntimeMOCO.weakDominates
       (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i))
       (ECRuntimeMOCO.lotz parent) :=
  ECRuntimeMOCO.lotz_prePareto_insideEither_comparable parent i hpre hinside
end ECRuntimeMOCOTest
