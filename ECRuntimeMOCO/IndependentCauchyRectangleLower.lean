import ECRuntimeMOCO.IndependentTranslatedCauchyProduct
import ECRuntimeMOCO.TranslatedCauchyTargetLaw

/-!
# C2, Stage 515: quantitative target bounds for normalized product Cauchy laws

This is a true probability bound for independent translated Cauchy mutation,
not only an inequality involving an unnormalized analytic density. It handles
arbitrary measurable *rectangular* targets and arbitrary coordinatewise PDF
minorants. Extending the result to general measurable target subsets of a
box requires the joint density identification/Fubini step.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The probability of hitting a product of coordinate targets is bounded
below by the product of their Cauchy density minorants times their volumes.
Every measure in this statement is normalized by Mathlib. -/
theorem independentTranslatedCauchyLaw_rectangle_lower (d : Nat)
    (center : RealPoint d) (scale : NNReal) (hscale : scale ≠ 0)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ i : Fin d, ∀ y, y ∈ boxes i →
      lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y) :
    (∏ i : Fin d, lower i * volume (boxes i)) ≤
      independentTranslatedCauchyLaw d center scale
        (Set.univ.pi boxes) := by
  rw [independentTranslatedCauchyLaw_rectangle]
  apply Finset.prod_le_prod
  · intro i _hi
    exact bot_le
  intro i _hi
  exact translatedCauchyLaw_target_mass_lower
    (center i) scale hscale (boxes i) (hboxes i) (lower i) (hminor i)

/-- The product-Cauchy distribution assigns positive probability to any
measurable product target with strictly positive coordinatewise minorants. -/
theorem independentTranslatedCauchyLaw_rectangle_pos_of_minorants
    (d : Nat) (center : RealPoint d) (scale : NNReal) (hscale : scale ≠ 0)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ i : Fin d, ∀ y, y ∈ boxes i →
      lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hpositive : ∀ i : Fin d, 0 < lower i * volume (boxes i)) :
    0 < independentTranslatedCauchyLaw d center scale
      (Set.univ.pi boxes) := by
  have hprod : 0 < (∏ i : Fin d, lower i * volume (boxes i)) := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact ENNReal.mul_pos_iff.mpr ⟨hpositive i, ih⟩
  exact lt_of_lt_of_le hprod
    (independentTranslatedCauchyLaw_rectangle_lower d center scale
      hscale boxes hboxes lower hminor)

end ECRuntimeMOCO
