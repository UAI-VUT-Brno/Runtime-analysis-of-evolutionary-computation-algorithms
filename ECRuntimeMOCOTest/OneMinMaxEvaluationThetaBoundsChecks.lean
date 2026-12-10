import ECRuntimeMOCO.OneMinMaxEvaluationThetaBounds
namespace ECRuntimeMOCOTest
example (n : Nat) (hn : 1 ≤ n)
    (hlog : (2 : Real) ≤ Real.log ((n : Real) + 1)) :
    ((n : Real) * (n : Real) / 2) * Real.log ((n : Real) + 1) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ∧
    1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ≤
      3 * (n : Real) * (n : Real) * Real.log ((n : Real) + 1) :=
  ECRuntimeMOCO.oneMinMax_uniform_evaluations_theta_bounds n hn hlog
end ECRuntimeMOCOTest
