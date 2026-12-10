import ECRuntimeMOCO.OneMinMaxEvaluationLogEnvelope
namespace ECRuntimeMOCOTest
example (n : Nat) :
    (1 : Real) + (n : Real) * ((n + 1 : Nat) : Real) *
        Real.log ((n : Real) + 1) - (n : Real) * (n : Real) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ∧
    (1 : Real) + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        (1 + Real.log (n : Real)) - (n : Real) * (n : Real) :=
  ECRuntimeMOCO.oneMinMax_uniform_evaluations_log_envelope n
end ECRuntimeMOCOTest
