import ECRuntimeMOCO.LOTZPreParetoMiddleComparable
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hlate : ECRuntime.leadingOnes parent < i.val)
    (hbefore : ECRuntimeMOCO.trailingZeros parent < i.rev.val) :
    ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i) =
      ECRuntimeMOCO.lotz parent :=
  ECRuntimeMOCO.lotz_oneBit_middle_neutral parent i hlate hbefore
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hlate : ECRuntime.leadingOnes parent < i.val)
    (hbefore : ECRuntimeMOCO.trailingZeros parent < i.rev.val) :
    ECRuntimeMOCO.weakDominates
      (ECRuntimeMOCO.lotz parent)
      (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i)) ∨
    ECRuntimeMOCO.weakDominates
      (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i))
      (ECRuntimeMOCO.lotz parent) :=
  ECRuntimeMOCO.lotz_oneBit_middle_comparable parent i hlate hbefore
example {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n)
    (hl : i.val ≠ (ECRuntimeMOCO.lotz parent).1)
    (ht : i.rev.val ≠ ECRuntimeMOCO.trailingZeros parent) :
    ECRuntimeMOCO.weakDominates (ECRuntimeMOCO.lotz parent)
      (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i)) ∨
      ECRuntimeMOCO.weakDominates
        (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring parent i))
        (ECRuntimeMOCO.lotz parent) :=
  ECRuntimeMOCO.lotz_prePareto_nonboundary_all_comparable parent i hpre hl ht
end ECRuntimeMOCOTest
