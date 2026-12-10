import ECRuntimeMOCO.CauchySelectedUniformBatch
import ECRuntimeMOCO.CauchyBatchSuccessProbability

/-!
# C2 / Zhang--Hu, Stage 575: density minorization survives elitist selection

Combine the *concrete*, translated product-Cauchy rectangle minorization with
the target-retaining survivor-selection rule.  The resulting success minorant
is uniform over all parents in an admissible region, including successful
parents.  No unjustified claim is made that the noncomputable selection map
is measurable, or that this target-centric selection is yet the source
paper's complete algorithm.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A coordinatewise lower density over a measurable target rectangle
gives a region-uniform geometric probability floor for the actually selected
member of an independent Cauchy offspring batch. -/
theorem independentCauchyBatch_selected_region_density_lower
    (k d : Nat) (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target)
    (parent : RealPoint d) (hparent : parent ∈ region) :
    1 - (1 - (∏ i : Fin d, lower i * volume (boxes i))) ^ k ≤
      independentCauchyBatchLaw k d parent scale
        {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  apply independentCauchyBatch_selected_region_success_ge
    k d scale region target htarget
    (∏ i : Fin d, lower i * volume (boxes i))
  · intro center hc
    exact independentCauchy_region_uniform_entry
      d scale hscale region target boxes hboxes lower
      hminor hsubset center hc
  · exact hparent

end ECRuntimeMOCO
