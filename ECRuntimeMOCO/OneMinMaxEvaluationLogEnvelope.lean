import ECRuntimeMOCO.OneMinMaxUniformObjectiveEvaluations
import ECRuntime.HarmonicLogLower
import ECRuntime.FitnessLevel

/-! M3 source-paper asymptotic bridge (real certificate). The *certified*
uniformly initialized SEMO evaluation formula is sandwiched between two
explicit logarithmic expressions. The ENNReal-to-Real transition and the
paper-exact Θ theorem are not claimed by this supporting candidate. -/
namespace ECRuntimeMOCO

/-- Explicit lower and upper logarithmic envelopes of the real-valued
uniform-initialization evaluation formula, including the first evaluation.
The inequalities use previously verified harmonic bounds rather than a
new independent runtime argument. -/
theorem oneMinMax_uniform_evaluations_log_envelope (n : Nat) :
    (1 : Real) + (n : Real) * ((n + 1 : Nat) : Real) *
        Real.log ((n : Real) + 1) - (n : Real) * (n : Real) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ∧
    (1 : Real) + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        (1 + Real.log (n : Real)) - (n : Real) * (n : Real) := by
  let coeff : Real := (n : Real) * ((n + 1 : Nat) : Real)
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hlow : coeff * Real.log ((n : Real) + 1) ≤
      coeff * ECRuntime.harmonicReal n :=
    mul_le_mul_of_nonneg_left
      (ECRuntime.proposed_harmonicReal_log_succ_le n) hcoeff
  have hhigh : coeff * ECRuntime.harmonicReal n ≤
      coeff * (1 + Real.log (n : Real)) :=
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hcoeff
  dsimp [coeff] at hlow hhigh
  constructor
  · linarith only [hlow]
  · linarith only [hhigh]

end ECRuntimeMOCO
