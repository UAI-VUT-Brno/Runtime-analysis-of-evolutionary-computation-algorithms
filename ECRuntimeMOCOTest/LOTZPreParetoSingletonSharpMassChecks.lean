import ECRuntimeMOCO.LOTZPreParetoSingletonSharpMass
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n) :
    parent ≠ ECRuntime.allOnes n :=
  ECRuntimeMOCO.lotz_prePareto_ne_allOnes parent hpre
example {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n) :
    (1 / (n : Real) : Real) ≤
      ECRuntimeMOCO.lotzFirstPhaseStrictMaxMass ({parent} :
        Finset (ECRuntime.BitString n)) :=
  ECRuntimeMOCO.lotz_prePareto_singleton_sharp_progress_mass parent hn hpre
end ECRuntimeMOCOTest
