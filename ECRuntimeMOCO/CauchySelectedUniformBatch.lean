import ECRuntimeMOCO.CauchySelectedBatchSuccess

/-!
# C2 / Zhang--Hu, Stage 570: selection success also for successful parents

The Cauchy offspring batch bound from Stage 565 covered parents outside the
target. The elitist survivor retains success for parents already inside the
target, so the same lower bound applies to EVERY admissible parent. The
selection map is not yet asserted measurable as a function; its success
event is identified with a measurable all-miss complement.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A uniform single-offspring minorant on an admissible parent region also
bounds the probability of selecting a successful survivor from any of those
parents, including those that already lie in the target. -/
theorem independentCauchyBatch_selected_region_success_ge
    (k d : Nat) (scale : NNReal)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : ∀ parent, parent ∈ region →
      q ≤ independentTranslatedCauchyLaw d parent scale target)
    (parent : RealPoint d) (hregion : parent ∈ region) :
    1 - (1 - q) ^ k ≤
      independentCauchyBatchLaw k d parent scale
        {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  classical
  by_cases hp : parent ∈ target
  · have hall :
        {batch : Fin k → RealPoint d |
          cauchyTargetElitistSelect parent target batch ∈ target} = Set.univ := by
      ext batch
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact cauchyTargetElitistSelect_parent_success parent target batch hp
    rw [hall]
    letI : IsProbabilityMeasure (independentCauchyBatchLaw k d parent scale) :=
      independentCauchyBatchLaw_probability k d parent scale
    simpa only [measure_univ] using
      (tsub_le_self : 1 - (1 - q) ^ k ≤ (1 : ENNReal))
  · exact independentCauchyBatch_selected_success_ge
      k d parent scale target htarget hp q (hminor parent hregion)

end ECRuntimeMOCO
