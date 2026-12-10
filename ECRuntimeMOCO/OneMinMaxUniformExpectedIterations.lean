import ECRuntimeMOCO.OneMinMaxUniformInitializationSum

/-!
M3-B6: normalize the certified finite sum of genuine singleton expected
runtimes by the positive cardinality of the uniform initial genotype law.
This is the exact uniform-initialization offspring-iteration expectation;
the paper's initial objective evaluation remains a distinct count to add.
No approximation or novel stochastic assumption is used.
-/
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

noncomputable def oneMinMaxUniformInitialExpectedIterations (n : Nat) : ENNReal :=
  ((Fintype.card (ECRuntime.BitString n) : ENNReal)⁻¹) *
    ∑ parent : ECRuntime.BitString n,
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget ({parent} : Finset (ECRuntime.BitString n))

/-- Normalize the certified singleton runtime sum under the actual
uniform genotype initialization. -/
theorem oneMinMax_uniform_initial_expectedIterations {n : Nat}
    (hn : 0 < n) :
    oneMinMaxUniformInitialExpectedIterations n =
      ENNReal.ofReal
        ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
          (n : Real) * (n : Real)) := by
  classical
  unfold oneMinMaxUniformInitialExpectedIterations
  rw [oneMinMax_singleton_runtime_sum_uniform hn]
  have hcard : Fintype.card (ECRuntime.BitString n) ≠ 0 :=
    Fintype.card_ne_zero
  have hnorm :
      ((Fintype.card (ECRuntime.BitString n) : ENNReal)⁻¹) *
        (Fintype.card (ECRuntime.BitString n) : ENNReal) = 1 := by
    apply ENNReal.inv_mul_cancel
    · exact_mod_cast hcard
    · exact ENNReal.natCast_ne_top _
  rw [← mul_assoc, hnorm, one_mul]

end ECRuntimeMOCO
