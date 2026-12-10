import ECRuntimeMOCO.LOTZOneBitPrefixCase
namespace ECRuntimeMOCOTest
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (h : ECRuntime.leadingOnes x < i.val) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).1 =
      (ECRuntimeMOCO.lotz x).1 :=
  ECRuntimeMOCO.lotz_oneBit_leading_eq_of_after_firstZero x i h
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (h : i.val < ECRuntime.leadingOnes x) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).1 = i.val :=
  ECRuntimeMOCO.lotz_oneBit_leading_eq_of_inside_prefix x i h
end ECRuntimeMOCOTest
