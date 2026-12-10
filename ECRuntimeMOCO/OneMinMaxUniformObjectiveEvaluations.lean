import ECRuntimeMOCO.OneMinMaxUniformExpectedIterations

/-!
M3-B6 source counting convention: the certified uniformly initialized
true-SEMO expected offspring iteration count does NOT include the first
objective evaluation of the initial individual. This explicitly defines
and proves the addition of the deterministic initial evaluation. A paper-
exact asymptotic statement and tie/duplicate conventions still require
correspondence, and no random-independent waiting-time assumption is used.
-/
namespace ECRuntimeMOCO

/-- Evaluation-count convention of the published uniformly initialized
one-bit SEMO: one initial objective evaluation plus one per iteration. -/
noncomputable def oneMinMaxUniformInitialExpectedEvaluations (n : Nat) : ENNReal :=
  1 + oneMinMaxUniformInitialExpectedIterations n

/-- Accounting for the initial evaluated point changes the certified
expected offspring-iteration count by exactly one. -/
theorem oneMinMax_uniform_expectedEvaluations_eq (n : Nat) (hn : 0 < n) :
    oneMinMaxUniformInitialExpectedEvaluations n =
      1 + ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) := by
  unfold oneMinMaxUniformInitialExpectedEvaluations
  rw [oneMinMax_uniform_initial_expectedIterations hn]

end ECRuntimeMOCO
