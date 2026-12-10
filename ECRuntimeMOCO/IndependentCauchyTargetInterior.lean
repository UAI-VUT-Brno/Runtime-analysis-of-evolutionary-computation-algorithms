import ECRuntimeMOCO.IndependentCauchyRectangleLower

/-!
# C2, Stage 520: normalized Cauchy hits for nonrectangular targets

A measurable target need not itself be a rectangle. If it contains one
coordinate rectangle carrying a quantitative product-density minorant,
monotonicity of the *normalized Mathlib product law* yields a quantitative
hitting bound for the whole target. This handles positive-interior targets;
Zhang--Hu's more general positive-volume conclusion still needs joint
Fubini/density identification for sets containing no product rectangle.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The product-Cauchy mass of an arbitrary target containing a rectangular
subset is at least the product of the coordinate density minorants and
coordinate Lebesgue measures of that rectangle. -/
theorem independentTranslatedCauchyLaw_target_lower_of_rectangle (d : Nat)
    (center : RealPoint d) (scale : NNReal) (hscale : scale ≠ 0)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ i : Fin d, ∀ y, y ∈ boxes i →
      lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (target : Set (RealPoint d))
    (hsubset : Set.univ.pi boxes ⊆ target) :
    (∏ i : Fin d, lower i * volume (boxes i)) ≤
      independentTranslatedCauchyLaw d center scale target := by
  exact le_trans
    (independentTranslatedCauchyLaw_rectangle_lower
      d center scale hscale boxes hboxes lower hminor)
    (measure_mono hsubset)

/-- Any target containing a coordinate box of positive minorized mass has
strictly positive one-step probability under the normalized Cauchy law. -/
theorem independentTranslatedCauchyLaw_target_pos_of_rectangle (d : Nat)
    (center : RealPoint d) (scale : NNReal) (hscale : scale ≠ 0)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ i : Fin d, ∀ y, y ∈ boxes i →
      lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hpositive : ∀ i : Fin d, 0 < lower i * volume (boxes i))
    (target : Set (RealPoint d))
    (hsubset : Set.univ.pi boxes ⊆ target) :
    0 < independentTranslatedCauchyLaw d center scale target := by
  exact lt_of_lt_of_le
    (independentTranslatedCauchyLaw_rectangle_pos_of_minorants
      d center scale hscale boxes hboxes lower hminor hpositive)
    (measure_mono hsubset)

end ECRuntimeMOCO
