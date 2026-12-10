import ECRuntimeMOCO.OneMinMaxSingletonExactRuntime
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example {n : Nat} (parent : ECRuntime.BitString n) :
    ECRuntimeMOCO.oneMinMaxValidInterval ({parent} : Finset (ECRuntime.BitString n)) :=
  ECRuntimeMOCO.oneMinMax_singleton_validInterval parent
example {n : Nat} (parent : ECRuntime.BitString n) :
    ECRuntimeMOCO.oneMinMaxMissingCount ({parent} : Finset (ECRuntime.BitString n)) = n :=
  ECRuntimeMOCO.oneMinMax_singleton_missingCount parent
example {n : Nat} (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup
      (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.oneMinMax)
      ECRuntimeMOCO.oneMinMaxCompleteTarget
        ({parent} : Finset (ECRuntime.BitString n)) =
    ENNReal.ofReal ((n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real)) :=
  ECRuntimeMOCO.oneMinMax_singleton_exactRuntime hn parent
end ECRuntimeMOCOTest
