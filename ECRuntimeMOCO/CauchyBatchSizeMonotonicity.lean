import ECRuntimeMOCO.CauchySelectedExactSuccessLaw
import ECRuntimeMOCO.CauchySelectedStrictProgress

/-!
# C2, Stage 605: batch-size monotonicity for target-elitist selection

For the explicitly modeled target-elitist independent translated-Cauchy
survivor, adding one offspring cannot worsen the selected target-hitting
probability. The proof uses the exact selected-success law and the
normalization of the single-offspring translated Cauchy measure. Neither
a measurable general EP survivor kernel nor the published multi-population
selection dynamics is claimed here.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The single-offspring failure probability is at most one, and its
(k+1)-st power is at most its k-th power. -/
theorem independentCauchy_one_step_failure_pow_succ_le
    (k d : Nat) (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) :
    (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ (k + 1) ≤
      (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k := by
  letI : IsProbabilityMeasure (independentTranslatedCauchyLaw d parent scale) :=
    independentTranslatedCauchyLaw_probability d parent scale
  have hle : independentTranslatedCauchyLaw d parent scale targetᶜ ≤ 1 := by
    calc
      independentTranslatedCauchyLaw d parent scale targetᶜ ≤
          independentTranslatedCauchyLaw d parent scale Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [pow_succ]
  calc
    (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k *
        independentTranslatedCauchyLaw d parent scale targetᶜ ≤
      (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k * 1 :=
        mul_le_mul_right hle _
    _ = (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k := mul_one _

/-- One extra offspring cannot decrease selected target success, including
when the parent itself already belongs to the target. -/
theorem independentCauchyBatch_selected_success_mono_succ
    (k d : Nat) (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} ≤
    independentCauchyBatchLaw (k + 1) d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  classical
  rw [independentCauchyBatch_selected_success_exact
      (k := k) parent scale target htarget,
    independentCauchyBatch_selected_success_exact
      (k := k + 1) parent scale target htarget]
  by_cases hp : parent ∈ target
  · simp only [if_pos hp]
    exact le_refl _
  · simp only [if_neg hp]
    exact tsub_le_tsub_left
      (independentCauchy_one_step_failure_pow_succ_le
        k d parent scale target) 1

/-- In the unsuccessful-parent case, the exact selected failure
probability is nonincreasing as the offspring batch is enlarged. -/
theorem independentCauchyBatch_selected_failure_antitone_succ
    (k d : Nat) (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (hparent : parent ∉ target) :
    independentCauchyBatchLaw (k + 1) d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} ≤
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} := by
  rw [independentCauchyBatch_selected_failure_exact
      (k := k + 1) parent scale target hparent,
    independentCauchyBatch_selected_failure_exact
      (k := k) parent scale target hparent]
  exact independentCauchy_one_step_failure_pow_succ_le
    k d parent scale target

end ECRuntimeMOCO
