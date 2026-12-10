import ECRuntimeMOCO.LOTZFirstParetoSharpRuntime

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest

example {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : ({parent} : Finset (ECRuntime.BitString n)) ∉
      ECRuntimeMOCO.lotzFirstParetoTarget) :
    (1 / (n : Real) : Real) ≤
      ECRuntime.driftAt (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz)
        ECRuntimeMOCO.lotzFirstParetoStoppedRealDeficit
          ({parent} : Finset _) :=
  ECRuntimeMOCO.lotz_firstParetoStoppedRealDeficit_drift_ge_singleton
    parent hn hpre

example {n : Nat} (hn : 0 < n)
    (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup
      (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz)
      ECRuntimeMOCO.lotzFirstParetoTarget ({parent} : Finset _) ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (n : Real))
      ECRuntimeMOCO.lotzFirstParetoStoppedRealDeficit
        ({parent} : Finset _)) :=
  ECRuntimeMOCO.lotzSEMO_firstPareto_runtimeSup_le_quadratic hn parent

example {n : Nat} (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup
      (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz)
      ECRuntimeMOCO.lotzFirstParetoTarget ({parent} : Finset _) ≤
      ENNReal.ofReal ((n : Real) ^ 2) :=
  ECRuntimeMOCO.lotzSEMO_firstPareto_runtimeSup_le_square hn parent

end ECRuntimeMOCOTest
