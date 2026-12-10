import ECRuntimeMOCO.CauchyIndependentBatch

/-!
# C2 / Stage 650: batch-success bound for general survivor selection

The source Zhang--Hu EP selector is not identical to the previously studied
target-elitist surrogate. This module isolates the *precise operator
contract* sufficient to transfer product-Cauchy offspring successes to
survivor successes. A candidate selector satisfying that contract inherits
the geometric bound, without assuming that the published tournament
selector has already been shown to satisfy it.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any survivor-selection rule that retains *some* target-hitting offspring
whenever one was generated has failure probability at most `(1-q)^k`.
This works for arbitrary (possibly nonmeasurable) selection functions as a
measure upper bound; a source-faithful measurable selection kernel is a
separate obligation. -/
theorem cauchy_batch_failure_le_of_selector_retains_success
    (k d : Nat) (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : q ≤ independentTranslatedCauchyLaw d center scale target)
    (select : (Fin k → RealPoint d) → RealPoint d)
    (hretain : ∀ batch : Fin k → RealPoint d,
      (∃ i : Fin k, batch i ∈ target) → select batch ∈ target) :
    independentCauchyBatchLaw k d center scale
      {batch | select batch ∉ target} ≤ (1 - q) ^ k := by
  have hsubset :
      {batch : Fin k → RealPoint d | select batch ∉ target} ⊆
        Set.univ.pi (fun _ : Fin k => targetᶜ) := by
    intro batch hfail
    change ∀ i : Fin k, i ∈ (Set.univ : Set (Fin k)) →
      batch i ∈ targetᶜ
    intro i _
    change batch i ∉ target
    intro hmem
    exact hfail (hretain batch ⟨i, hmem⟩)
  calc
    independentCauchyBatchLaw k d center scale
      {batch | select batch ∉ target} ≤
        independentCauchyBatchLaw k d center scale
          (Set.univ.pi (fun _ : Fin k => targetᶜ)) := measure_mono hsubset
    _ ≤ (1 - q) ^ k :=
      independentCauchyBatch_all_miss_le
        k d center scale target htarget q hminor

end ECRuntimeMOCO
