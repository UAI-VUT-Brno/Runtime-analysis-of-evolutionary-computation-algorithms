import ECRuntimeMOCO.LOTZPreParetoCrossObjectiveStable
namespace ECRuntimeMOCOTest
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz x).1 + (ECRuntimeMOCO.lotz x).2 < n)
    (hinside : i.val < (ECRuntimeMOCO.lotz x).1) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).2 =
      (ECRuntimeMOCO.lotz x).2 :=
  ECRuntimeMOCO.lotz_prePareto_insideLeading_trailingStable x i hpre hinside
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n)
    (hpre : (ECRuntimeMOCO.lotz x).1 + (ECRuntimeMOCO.lotz x).2 < n)
    (hinside : i.rev.val < ECRuntimeMOCO.trailingZeros x) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring x i)).1 =
      (ECRuntimeMOCO.lotz x).1 :=
  ECRuntimeMOCO.lotz_prePareto_insideTrailing_leadingStable x i hpre hinside
end ECRuntimeMOCOTest
