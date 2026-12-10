import ECRuntimeMOCO.OneMinMaxUniformExpectedIterations
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example {n : Nat} (hn : 0 < n) :
    ECRuntimeMOCO.oneMinMaxUniformInitialExpectedIterations n =
      ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) :=
  ECRuntimeMOCO.oneMinMax_uniform_initial_expectedIterations hn
end ECRuntimeMOCOTest
