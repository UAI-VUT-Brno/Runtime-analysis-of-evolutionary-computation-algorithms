import ECRuntimeMOCO.OneMinMaxUniformObjectiveEvaluations
namespace ECRuntimeMOCOTest
example (n : Nat) (hn : 0 < n) :
    ECRuntimeMOCO.oneMinMaxUniformInitialExpectedEvaluations n =
      1 + ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) :=
  ECRuntimeMOCO.oneMinMax_uniform_expectedEvaluations_eq n hn
end ECRuntimeMOCOTest
