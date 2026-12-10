import ECRuntimeMOCO.OneMinMaxUniformInitializationSum
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example {n : Nat} (hn : 0 < n) :
    (∑ parent : ECRuntime.BitString n,
      ECRuntime.runtimeSup (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.oneMinMax)
        ECRuntimeMOCO.oneMinMaxCompleteTarget
        ({parent} : Finset (ECRuntime.BitString n))) =
      (Fintype.card (ECRuntime.BitString n) : ENNReal) *
      ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) :=
  ECRuntimeMOCO.oneMinMax_singleton_runtime_sum_uniform hn
end ECRuntimeMOCOTest
