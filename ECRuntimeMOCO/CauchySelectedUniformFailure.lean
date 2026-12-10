import ECRuntimeMOCO.CauchySelectedEventMeasurable
import ECRuntimeMOCO.CauchySelectedUniformBatch

/-!
# C2 / Zhang--Hu (2015), Stage 585: measurable failure probability

The fully selected-success event, rather than an arbitrary chosen point,
is measurable. Its complement has a geometric upper bound uniform over
all parents in the prescribed region. This is the correct event-level
interface for a subsequent measurable selection kernel.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Measurability of survivor failure, even though the entire noncomputable
selection function has not yet been proved measurable. -/
theorem cauchySelectedFailure_measurable {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (htarget : MeasurableSet target) :
    MeasurableSet {batch : Fin k → RealPoint d |
      cauchyTargetElitistSelect parent target batch ∉ target} := by
  exact (cauchySelectedSuccess_measurable parent target htarget).compl

/-- A pointwise minorant on the single-offspring target mass yields a
uniform failure upper bound for the selected target-elitist survivor.
For successful parents the failure probability is actually zero. -/
theorem independentCauchyBatch_selected_region_failure_le
    (k d : Nat) (scale : NNReal)
    (region target : Set (RealPoint d))
    (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : ∀ parent, parent ∈ region →
      q ≤ independentTranslatedCauchyLaw d parent scale target)
    (parent : RealPoint d) (hregion : parent ∈ region) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} ≤
        (1 - q) ^ k := by
  classical
  by_cases hp : parent ∈ target
  · have hempty :
        {batch : Fin k → RealPoint d |
          cauchyTargetElitistSelect parent target batch ∉ target} =
        (∅ : Set (Fin k → RealPoint d)) := by
      ext batch
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hfail
      exact hfail
        (cauchyTargetElitistSelect_parent_success parent target batch hp)
    rw [hempty]
    simp
  · rw [cauchySelectedFailure_eq_allMiss parent target hp]
    exact independentCauchyBatch_all_miss_le
      k d parent scale target htarget q (hminor parent hregion)

end ECRuntimeMOCO
