import ECRuntimeMOCO.CauchyBatchSizeMonotonicity

/-!
# C2 / Stage 610: monotonicity for arbitrary offspring batch sizes

Stage 605 compares consecutive numbers of independent Cauchy offspring.
Induction now turns that one-step result into full monotonicity of the
actual target-elitist batch success (and failure) probabilities. This is
still the explicitly modeled target-elitist selector rather than the full
Zhang--Hu population selection kernel.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any increase of offspring batch size weakly increases the probability
that the target-elitist selected survivor belongs to a measurable target. -/
theorem independentCauchyBatch_selected_success_mono
    (k m d : Nat) (hkm : k ≤ m)
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} ≤
    independentCauchyBatchLaw m d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
      exact ih.trans
        (independentCauchyBatch_selected_success_mono_succ
          m d parent scale target htarget)

/-- The corresponding selected-failure probability is antitone in the
batch size for a parent outside the target. -/
theorem independentCauchyBatch_selected_failure_antitone
    (k m d : Nat) (hkm : k ≤ m)
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (hparent : parent ∉ target) :
    independentCauchyBatchLaw m d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} ≤
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
      exact (independentCauchyBatch_selected_failure_antitone_succ
        m d parent scale target hparent).trans ih

end ECRuntimeMOCO
