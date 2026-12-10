import ECRuntimeMOCO.LOTZPreParetoSingletonKernelClosed
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      ({parent} : Finset (ECRuntime.BitString n)) next ≠ 0) :
    next.card = 1 :=
  ECRuntimeMOCO.lotz_prePareto_singleton_kernel_successor_card
    parent next hn hpre hweight
example {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n)
    (hbad : next.card ≠ 1) :
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      ({parent} : Finset (ECRuntime.BitString n)) next = 0 :=
  ECRuntimeMOCO.lotz_prePareto_singleton_bad_successor_mass_zero
    parent next hn hpre hbad
end ECRuntimeMOCOTest
