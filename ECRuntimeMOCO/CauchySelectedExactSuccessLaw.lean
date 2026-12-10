import ECRuntimeMOCO.CauchySelectedUniformFailure

/-!
# C2 / Zhang--Hu (2015), Stage 590: exact target-membership law of selection

The target-elitist batch survivor's *membership event* has an exact
probability, including a successful parent. No measurability of the
entire noncomputable selection function is assumed. This is the exact
one-step success law for the explicitly modeled target-elitist variant,
not the full published evolutionary-programming survivor kernel.
-/

open MeasureTheory

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The probability that the selected survivor hits a measurable target
is exactly the complement of the k-fold independent-offspring failure
probability, when the parent has not yet hit the target. -/
theorem independentCauchyBatch_selected_success_exact_outside {k d : Nat}
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d))
    (htarget : MeasurableSet target) (hparent : parent ∉ target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} =
      1 - (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k := by
  letI : IsProbabilityMeasure
      (independentCauchyBatchLaw k d parent scale) :=
    independentCauchyBatchLaw_probability k d parent scale
  classical
  -- Unlike `failure = successᶜ`, the converse uses classical double-negation.
  -- Record the equality of events propositionally, not with `change`.
  have hset :
      {batch : Fin k → RealPoint d |
        cauchyTargetElitistSelect parent target batch ∈ target} =
      ({batch : Fin k → RealPoint d |
        cauchyTargetElitistSelect parent target batch ∉ target} :
          Set (Fin k → RealPoint d))ᶜ := by
    ext batch
    simp
  rw [hset, prob_compl_eq_one_sub
    (cauchySelectedFailure_measurable parent target htarget)]
  rw [independentCauchyBatch_selected_failure_exact
    parent scale target hparent]

/-- Exact selected target-hitting probability, including the case where
the parent is already in the target (where success is certain). -/
theorem independentCauchyBatch_selected_success_exact {k d : Nat}
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} =
    if parent ∈ target then 1 else
      1 - (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k := by
  classical
  by_cases hp : parent ∈ target
  · have hall :
        {batch : Fin k → RealPoint d |
          cauchyTargetElitistSelect parent target batch ∈ target} =
        Set.univ := by
      ext batch
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact cauchyTargetElitistSelect_parent_success parent target batch hp
    haveI : IsProbabilityMeasure
        (independentCauchyBatchLaw k d parent scale) :=
      independentCauchyBatchLaw_probability k d parent scale
    simp only [if_pos hp]
    rw [hall]
    exact measure_univ
  · simp only [if_neg hp]
    exact independentCauchyBatch_selected_success_exact_outside
      parent scale target htarget hp

end ECRuntimeMOCO
