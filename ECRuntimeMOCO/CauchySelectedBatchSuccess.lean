import ECRuntimeMOCO.CauchyBatchElitistSelection

/-!
# C2 / Zhang--Hu (2015), Stage 565: success of target-elitist selection

The independent offspring batch probability can be transferred to the
actual event that the selected survivor belongs to the target. This is an
exact set identity for a parent outside the target and requires no claim
that the current noncomputable selector is measurable as a map. That
measurability and the resulting Markov transition kernel remain open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- When the parent is unsuccessful, the survivor is successful precisely
when some offspring in the batch belongs to the target. -/
theorem cauchyTargetElitistSelect_success_set_outside {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (hparent : parent ∉ target) :
    {batch : Fin k → RealPoint d |
      cauchyTargetElitistSelect parent target batch ∈ target} =
      cauchyBatchSomeHit target := by
  ext batch
  rw [Set.mem_setOf_eq]
  exact (cauchyTargetElitistSelect_success_iff parent target batch).trans
    (by simp [hparent])

/-- Every target-elitist batch selection from a non-target parent succeeds
with at least the geometric batch-success probability induced by a
one-offspring target-mass minorant. -/
theorem independentCauchyBatch_selected_success_ge (k d : Nat)
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (hparent : parent ∉ target)
    (q : ENNReal)
    (hq : q ≤ independentTranslatedCauchyLaw d parent scale target) :
    1 - (1 - q) ^ k ≤
      independentCauchyBatchLaw k d parent scale
        {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  rw [cauchyTargetElitistSelect_success_set_outside parent target hparent]
  exact independentCauchyBatch_some_hit_ge k d parent scale target htarget q hq

end ECRuntimeMOCO
