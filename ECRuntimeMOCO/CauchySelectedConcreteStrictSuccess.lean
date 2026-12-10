import ECRuntimeMOCO.CauchySelectedStrictProgress
import ECRuntimeMOCO.CauchySelectedRegionDensity

/-!
# C2, Stage 600: positive success from a concrete product-Cauchy minorant

A uniform strictly positive density lower bound on a measurable target
rectangle yields a strictly positive selected-survivor target-hit
probability for every parent in an admissible region and a nonempty batch.
The selection operator is the explicitly defined target-elitist variant;
measurability of a full published EP population selection kernel remains
an open research goal.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Positive target-rectangle mass, concrete translated-Cauchy density
minorization and at least one offspring imply positive success probability
for the target-elitist selected survivor. -/
theorem independentCauchyBatch_selected_region_density_success_pos
    (k d : Nat) (hk : 0 < k)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target)
    (hpositive : 0 < (∏ i : Fin d, lower i * volume (boxes i)))
    (parent : RealPoint d) (hregion : parent ∈ region) :
    0 < independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  apply independentCauchyBatch_selected_region_success_pos
    k d hk scale region target htarget
    (∏ i : Fin d, lower i * volume (boxes i)) hpositive
  · intro center hcenter
    exact independentCauchy_region_uniform_entry
      d scale hscale region target boxes hboxes lower
      hminor hsubset center hcenter
  · exact hregion

end ECRuntimeMOCO
