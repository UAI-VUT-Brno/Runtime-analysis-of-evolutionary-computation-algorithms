import ECRuntimeMOCO.LOTZOneBitReverseComplement
namespace ECRuntimeMOCOTest
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n) :
    ECRuntimeMOCO.reversedComplement (ECRuntimeMOCO.oneBitOffspring x i) =
      ECRuntimeMOCO.oneBitOffspring (ECRuntimeMOCO.reversedComplement x) i.rev :=
  ECRuntimeMOCO.reversedComplement_oneBitOffspring x i
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (h : ECRuntimeMOCO.trailingZeros x < i.rev.val) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).2 =
      (ECRuntimeMOCO.lotz x).2 :=
  ECRuntimeMOCO.lotz_oneBit_trailing_eq_of_before_suffix x i h
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (h : i.rev.val < ECRuntimeMOCO.trailingZeros x) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).2 = i.rev.val :=
  ECRuntimeMOCO.lotz_oneBit_trailing_eq_of_inside_suffix x i h
end ECRuntimeMOCOTest
