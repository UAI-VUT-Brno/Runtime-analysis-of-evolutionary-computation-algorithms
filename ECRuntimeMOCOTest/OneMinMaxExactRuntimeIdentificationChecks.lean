import ECRuntimeMOCO.OneMinMaxExactRuntimeIdentification
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup
      (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.oneMinMax)
      ECRuntimeMOCO.oneMinMaxIntervalResolvedOrInvalid start =
      ENNReal.ofReal (ECRuntimeMOCO.oneMinMaxGuardedExactBudget start) :=
  ECRuntimeMOCO.oneMinMax_guarded_exactRuntime_eq_budget hn start
example {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : ECRuntimeMOCO.oneMinMaxValidInterval start) :
    ECRuntime.runtimeSup
      (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.oneMinMax)
      ECRuntimeMOCO.oneMinMaxCompleteTarget start =
      ENNReal.ofReal (ECRuntimeMOCO.oneMinMaxExactBudget n
        (ECRuntimeMOCO.oneMinMaxMissingCount start)) :=
  ECRuntimeMOCO.oneMinMax_interval_exactRuntime_eq_budget hn start hstart
end ECRuntimeMOCOTest
