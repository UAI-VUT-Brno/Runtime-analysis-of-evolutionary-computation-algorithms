import ECRuntimeMOCO.CauchyExplicitConstant
import ECRuntimeMOCO.NormalizedContinuousLaws

/-!
# C2, Stage 495: converting positive densities into target probability

Unlike earlier pointwise density results, this lemma controls the mass of a
measurable target under a *normalized* law. It reuses Mathlib's `withDensity`
identity, `setLIntegral_const`, and `setLIntegral_mono'`. The target-specific
Cauchy PDF lower bound is supplied as an explicit premise: identifying a
translated, finite-dimensional product Cauchy kernel is still future work.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A pointwise minorant of a density on a measurable target implies a
measure-level lower bound for the associated density-weighted measure. -/
theorem withDensity_target_mass_lower
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ENNReal)
    (s : Set α) (hs : MeasurableSet s) (c : ENNReal)
    (hminor : ∀ x, x ∈ s → c ≤ f x) :
    c * μ s ≤ (μ.withDensity f) s := by
  calc
    c * μ s = ∫⁻ x in s, c ∂μ :=
      (setLIntegral_const s c).symm
    _ ≤ ∫⁻ x in s, f x ∂μ :=
      setLIntegral_mono' hs hminor
    _ = (μ.withDensity f) s :=
      (withDensity_apply f hs).symm

/-- One-dimensional normalized Mathlib Cauchy mutation assigns at least
`c * volume s` probability to a measurable target where its PDF is bounded
below by `c`. The nonzero scale excludes the Dirac case. -/
theorem centeredCauchyLaw_target_mass_lower
    (scale : NNReal) (hscale : scale ≠ 0)
    (s : Set Real) (hs : MeasurableSet s) (c : ENNReal)
    (hminor : ∀ x, x ∈ s → c ≤ ProbabilityTheory.cauchyPDF 0 scale x) :
    c * (volume s) ≤ centeredCauchyLaw scale s := by
  rw [centeredCauchyLaw_withDensity scale hscale]
  exact withDensity_target_mass_lower volume
    (ProbabilityTheory.cauchyPDF 0 scale) s hs c hminor

/-- Any strictly positive target-volume minorant yields positive hitting
probability for the normalized centered Cauchy distribution. -/
theorem centeredCauchyLaw_target_mass_pos
    (scale : NNReal) (hscale : scale ≠ 0)
    (s : Set Real) (hs : MeasurableSet s) (c : ENNReal)
    (hminor : ∀ x, x ∈ s → c ≤ ProbabilityTheory.cauchyPDF 0 scale x)
    (hproduct : 0 < c * (volume s)) :
    0 < centeredCauchyLaw scale s := by
  exact lt_of_lt_of_le hproduct
    (centeredCauchyLaw_target_mass_lower scale hscale s hs c hminor)

end ECRuntimeMOCO
