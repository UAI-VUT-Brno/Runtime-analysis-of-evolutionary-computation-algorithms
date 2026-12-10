import ECRuntimeMOCO.OneMinMaxEvaluationLogEnvelope

/-!
# M3-B6: explicit eventually-logarithmic two-sided bounds

Pass A. The already certified *exact* evaluation expectation in the
formal actual-SEMO model equals `1 + n(n+1) H_n - n^2`. For a sufficiently
large dimension (`log(n+1) ≥ 2`), Mathlib's certified harmonic envelopes
show its value lies between `(n²/2) log(n+1)` and `3 n² log(n+1)`.
This is the analytic asymptotic comparison for the TRUE formal SEMO runtime,
not a replacement Markov chain. It does not resolve the source paper's
duplicate-objective tie rule and is not a verified `IsTheta` theorem yet.

Pass B. Reuse the audited `oneMinMax_uniform_evaluations_log_envelope`,
`Real.log_le_log`, and ordered-ring nonnegativity, never a new harmonic
integral proof. No hidden hypothesis on n is introduced: the logarithmic
threshold is written explicitly in the theorem type.
-/

namespace ECRuntimeMOCO

/-- Concrete eventually-two-sided comparison required before matching the
source's Θ(n² log n) evaluation theorem to the certified actual-SEMO model. -/
theorem oneMinMax_uniform_evaluations_theta_bounds (n : Nat)
    (hn : 1 ≤ n)
    (hlog : (2 : Real) ≤ Real.log ((n : Real) + 1)) :
    ((n : Real) * (n : Real) / 2) * Real.log ((n : Real) + 1) ≤
      1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ∧
    1 + (n : Real) * ((n + 1 : Nat) : Real) *
        ECRuntime.harmonicReal n - (n : Real) * (n : Real) ≤
      3 * (n : Real) * (n : Real) * Real.log ((n : Real) + 1) := by
  have hnR : (1 : Real) ≤ (n : Real) := by exact_mod_cast hn
  have hnCast : ((n + 1 : Nat) : Real) = (n : Real) + 1 := by push_cast; ring
  have hLnonneg : 0 ≤ Real.log ((n : Real) + 1) := by linarith
  have hsq : 0 ≤ (n : Real) * (n : Real) := by positivity
  have hgap : 0 ≤
      (n : Real) * (n : Real) * (Real.log ((n : Real) + 1) - 2) :=
    mul_nonneg hsq (sub_nonneg.mpr hlog)
  have hpositive : 0 ≤ (n : Real) := by linarith
  have hcoeff : (n : Real) * ((n + 1 : Nat) : Real) ≤
      2 * (n : Real) * (n : Real) := by
    rw [hnCast]
    have hprod : 0 ≤ (n : Real) * ((n : Real) - 1) :=
      mul_nonneg hpositive (by linarith)
    nlinarith [hprod]
  have hcoeffnonneg : 0 ≤ (n : Real) * ((n + 1 : Nat) : Real) := by
    positivity
  have hlogle : Real.log (n : Real) ≤
      Real.log ((n : Real) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogterm :
      (n : Real) * ((n + 1 : Nat) : Real) * Real.log (n : Real) ≤
      (n : Real) * ((n + 1 : Nat) : Real) *
        Real.log ((n : Real) + 1) :=
    mul_le_mul_of_nonneg_left hlogle hcoeffnonneg
  have hcoefficientLog :
      (n : Real) * ((n + 1 : Nat) : Real) *
        Real.log ((n : Real) + 1) ≤
      (2 * (n : Real) * (n : Real)) *
        Real.log ((n : Real) + 1) :=
    mul_le_mul_of_nonneg_right hcoeff hLnonneg
  have hbase : 1 + (n : Real) ≤
      (n : Real) * (n : Real) * Real.log ((n : Real) + 1) := by
    have hprod : 0 ≤ ((n : Real) - 1) * (2 * (n : Real) + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod, hgap]
  obtain ⟨hlower, hupper⟩ := oneMinMax_uniform_evaluations_log_envelope n
  rw [hnCast] at hlower hupper ⊢
  constructor
  · nlinarith [hgap, mul_nonneg hpositive hLnonneg]
  · nlinarith [hlogterm, hcoefficientLog, hbase]

end ECRuntimeMOCO
