import ECRuntimeMOCO.CauchySelectedRegionDensity

/-!
# C2 / Zhang--Hu (2015), Stage 580: exact selected success/failure events

A noncomputable choice of a successful offspring need not be asserted
measurable as an entire selector merely to compute its *target-membership*
event. The event is exactly either the whole batch space (successful parent)
or the measurable some-hit event (unsuccessful parent). Moreover, the exact
failure law is a k-th power of the one-offspring failure mass.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Target membership of the selected survivor is a measurable event,
including for the noncomputably chosen successful offspring. This does not
claim the complete selector is a measurable function. -/
theorem cauchySelectedSuccess_measurable {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (htarget : MeasurableSet target) :
    MeasurableSet
      {batch : Fin k → RealPoint d |
        cauchyTargetElitistSelect parent target batch ∈ target} := by
  classical
  by_cases hp : parent ∈ target
  · have hall :
        {batch : Fin k → RealPoint d |
          cauchyTargetElitistSelect parent target batch ∈ target} =
          Set.univ := by
      ext batch
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact cauchyTargetElitistSelect_parent_success parent target batch hp
    rw [hall]
    exact MeasurableSet.univ
  · rw [cauchyTargetElitistSelect_success_set_outside parent target hp]
    exact (cauchyBatchAllMiss_measurable target htarget).compl

/-- For an unsuccessful parent, the survivor is unsuccessful if and only if
all independent offspring miss the target. -/
theorem cauchySelectedFailure_eq_allMiss {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (hparent : parent ∉ target) :
    {batch : Fin k → RealPoint d |
      cauchyTargetElitistSelect parent target batch ∉ target} =
      Set.univ.pi (fun _ : Fin k => targetᶜ) := by
  have hsuccess := cauchyTargetElitistSelect_success_set_outside
    (k := k) parent target hparent
  have hcomp := congrArg
    (fun s : Set (Fin k → RealPoint d) => sᶜ) hsuccess
  -- The complement of the success set is definitionally the failure set,
  -- but Lean does not automatically change that set comprehension for `simpa`.
  change ({batch : Fin k → RealPoint d |
      cauchyTargetElitistSelect parent target batch ∈ target} :
        Set (Fin k → RealPoint d))ᶜ =
      Set.univ.pi (fun _ : Fin k => targetᶜ)
  simpa only [cauchyBatchSomeHit, compl_compl] using hcomp

/-- Exact k-fold failure probability after target-elitist selection from an
unsuccessful parent, not merely an upper or lower bound. -/
theorem independentCauchyBatch_selected_failure_exact {k d : Nat}
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d))
    (hparent : parent ∉ target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} =
    (independentTranslatedCauchyLaw d parent scale targetᶜ) ^ k := by
  rw [cauchySelectedFailure_eq_allMiss parent target hparent]
  exact independentCauchyBatch_all_miss k d parent scale target

end ECRuntimeMOCO
