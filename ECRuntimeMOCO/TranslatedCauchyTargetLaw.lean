import ECRuntimeMOCO.CauchyBoxTargetIntegral

/-!
# C2, Stage 505: target probability under an actual translated Cauchy law

The analytic product-density bound established earlier is not yet a law of
independent translated coordinates.  Here we advance the genuinely normalized
one-dimensional component instead: Mathlib's Cauchy *measure* (not merely an
unnormalized formula) has the exact `volume.withDensity` representation for
any nonzero scale and arbitrary location. This supports later independent
products and finally a genuine continuous mutation kernel.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Every translated Cauchy distribution supplied by Mathlib is a
probability measure, including all nonzero location parameters. -/
theorem translatedCauchyLaw_probability (center : Real) (scale : NNReal) :
    IsProbabilityMeasure (ProbabilityTheory.cauchyMeasure center scale) := by
  infer_instance

/-- For any center and nonzero scale, a pointwise lower Cauchy PDF bound
on a measurable target yields a bound on its *normalized* target probability. -/
theorem translatedCauchyLaw_target_mass_lower
    (center : Real) (scale : NNReal) (hscale : scale ≠ 0)
    (target : Set Real) (htarget : MeasurableSet target)
    (c : ENNReal)
    (hminor : ∀ y, y ∈ target →
      c ≤ ProbabilityTheory.cauchyPDF center scale y) :
    c * volume target ≤
      ProbabilityTheory.cauchyMeasure center scale target := by
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero center hscale]
  exact withDensity_target_mass_lower volume
    (ProbabilityTheory.cauchyPDF center scale) target htarget c hminor

/-- A positive target-volume minorant guarantees positive one-step hit
probability for the actual normalized translated Cauchy measure. -/
theorem translatedCauchyLaw_target_mass_pos
    (center : Real) (scale : NNReal) (hscale : scale ≠ 0)
    (target : Set Real) (htarget : MeasurableSet target)
    (c : ENNReal)
    (hminor : ∀ y, y ∈ target →
      c ≤ ProbabilityTheory.cauchyPDF center scale y)
    (hpositive : 0 < c * volume target) :
    0 < ProbabilityTheory.cauchyMeasure center scale target := by
  exact lt_of_lt_of_le hpositive
    (translatedCauchyLaw_target_mass_lower center scale hscale
      target htarget c hminor)

end ECRuntimeMOCO
