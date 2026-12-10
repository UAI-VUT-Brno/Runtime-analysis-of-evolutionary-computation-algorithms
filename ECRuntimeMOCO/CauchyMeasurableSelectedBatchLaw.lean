import ECRuntimeMOCO.CauchySelectionRetentionInterface

/-!
# C2 / Stage 655: a genuine measurable batch-survivor law

The earlier selector result bounded the measure of a preimage even for an
abstract, possibly nonmeasurable function. This stage additionally
constructs the pushforward *probability measure* of a measurable survivor
selector applied to a product-Cauchy batch. It preserves normalization and
transfers the geometric failure bound to the selected individual's law.
Showing that Zhang--Hu's published tournament selector is measurable and
satisfies the retention contract remains a source-facing obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The distribution of a measurable survivor-selection function applied
to a genuine independent translated-Cauchy offspring batch. -/
noncomputable def cauchyMeasurableSelectedBatchLaw
    (k d : Nat) (center : RealPoint d) (scale : NNReal)
    (select : (Fin k → RealPoint d) → RealPoint d) :
    Measure (RealPoint d) :=
  (independentCauchyBatchLaw k d center scale).map select

/-- Measurable selection preserves total probability mass exactly. -/
theorem cauchyMeasurableSelectedBatchLaw_probability
    (k d : Nat) (center : RealPoint d) (scale : NNReal)
    (select : (Fin k → RealPoint d) → RealPoint d)
    (hmeas : Measurable select) :
    IsProbabilityMeasure
      (cauchyMeasurableSelectedBatchLaw k d center scale select) := by
  letI : IsProbabilityMeasure (independentCauchyBatchLaw k d center scale) :=
    independentCauchyBatchLaw_probability k d center scale
  unfold cauchyMeasurableSelectedBatchLaw
  exact Measure.isProbabilityMeasure_map hmeas.aemeasurable

/-- Any measurable selector satisfying the stated target retention
contract inherits the source-independent Cauchy batch-failure bound. -/
theorem cauchyMeasurableSelectedBatchLaw_failure_le
    (k d : Nat) (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : q ≤ independentTranslatedCauchyLaw d center scale target)
    (select : (Fin k → RealPoint d) → RealPoint d)
    (hmeas : Measurable select)
    (hretain : ∀ batch : Fin k → RealPoint d,
      (∃ i : Fin k, batch i ∈ target) → select batch ∈ target) :
    cauchyMeasurableSelectedBatchLaw k d center scale select
      targetᶜ ≤ (1 - q) ^ k := by
  unfold cauchyMeasurableSelectedBatchLaw
  rw [Measure.map_apply hmeas htarget.compl]
  exact cauchy_batch_failure_le_of_selector_retains_success
    k d center scale target htarget q hminor select hretain

end ECRuntimeMOCO
