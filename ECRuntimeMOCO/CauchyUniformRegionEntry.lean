import ECRuntimeMOCO.IndependentCauchyTargetInterior

/-!
# C2 / F2, Stage 530: a uniform Cauchy entry bound on a search region

The Zhang--Hu fixed-scale argument needs a *single* positive probability
that works for every admissible parent, not a different lower bound at each
parent. A coordinatewise density minorant uniform over the current search
region gives exactly that constant for the normalized independent Cauchy
product law, for targets containing a positive-volume coordinate rectangle.
It does not yet cover general measurable targets with positive volume but
empty interior, nor prove the population process remains within the region.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A common coordinatewise minorant on every admissible parent yields a
common (parent-independent) quantitative probability of entering a target. -/
theorem independentCauchy_region_uniform_entry (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d))
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target) :
    ∀ center, center ∈ region →
      (∏ i : Fin d, lower i * volume (boxes i)) ≤
        independentTranslatedCauchyLaw d center scale target := by
  intro center hc
  exact independentTranslatedCauchyLaw_target_lower_of_rectangle
    d center scale hscale boxes hboxes lower (hminor center hc)
    target hsubset

/-- The shared bound is strictly positive when all coordinate intervals
have positive minorized volume. The same δ works for every parent. -/
theorem independentCauchy_region_uniform_positive_entry (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d))
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hpositive : ∀ i : Fin d, 0 < lower i * volume (boxes i))
    (hsubset : Set.univ.pi boxes ⊆ target) :
    0 < (∏ i : Fin d, lower i * volume (boxes i)) ∧
      ∀ center, center ∈ region →
        (∏ i : Fin d, lower i * volume (boxes i)) ≤
          independentTranslatedCauchyLaw d center scale target := by
  classical
  constructor
  · induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact ENNReal.mul_pos_iff.mpr ⟨hpositive i, ih⟩
  · exact independentCauchy_region_uniform_entry
      d scale hscale region target boxes hboxes lower hminor hsubset

end ECRuntimeMOCO
