import ECRuntimeMOCO.CauchyIndependentBatch

/-!
# C2 / Stage 555: genuine success probability in a Cauchy offspring batch

For k independent multidimensional Cauchy offspring, the complement of
``every offspring misses the target'' is the event that at least one
enters the measurable target.  Mathlib's normalized product measure and
measurable product events turn the existing all-miss upper bound into a
quantitative success-probability lower bound. This is the offspring
sampling part of Zhang--Hu's k-offspring result, before survivor selection.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- At least one coordinate of a finite offspring batch falls in target. -/
def cauchyBatchSomeHit {k d : Nat}
    (target : Set (RealPoint d)) : Set (Fin k → RealPoint d) :=
  (Set.univ.pi (fun _ : Fin k => targetᶜ))ᶜ

/-- The all-miss product event is measurable for measurable targets. -/
theorem cauchyBatchAllMiss_measurable {k d : Nat}
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    MeasurableSet (Set.univ.pi (fun _ : Fin k => targetᶜ)) := by
  exact MeasurableSet.univ_pi (fun _ => htarget.compl)

/-- A single-offspring success minorant q yields the exact geometric
lower bound for the event that at least one batch member succeeds. -/
theorem independentCauchyBatch_some_hit_ge (k d : Nat)
    (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hq : q ≤ independentTranslatedCauchyLaw d center scale target) :
    1 - (1 - q) ^ k ≤
      independentCauchyBatchLaw k d center scale
        (cauchyBatchSomeHit target) := by
  letI : IsProbabilityMeasure (independentCauchyBatchLaw k d center scale) :=
    independentCauchyBatchLaw_probability k d center scale
  have hmiss := independentCauchyBatch_all_miss_le
    k d center scale target htarget q hq
  calc
    1 - (1 - q) ^ k ≤
        1 - independentCauchyBatchLaw k d center scale
          (Set.univ.pi (fun _ : Fin k => targetᶜ)) :=
      tsub_le_tsub_left hmiss 1
    _ = independentCauchyBatchLaw k d center scale
          (cauchyBatchSomeHit target) := by
      exact (prob_compl_eq_one_sub
        (μ := independentCauchyBatchLaw k d center scale)
        (cauchyBatchAllMiss_measurable target htarget)).symm

/-- The region-independent one-offspring bound therefore controls
successful batches uniformly for all admissible parents. -/
theorem independentCauchyBatch_region_some_hit_ge (k d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target) :
    ∀ center, center ∈ region →
      1 - (1 - (∏ i : Fin d, lower i * volume (boxes i))) ^ k ≤
        independentCauchyBatchLaw k d center scale
          (cauchyBatchSomeHit target) := by
  intro center hc
  apply independentCauchyBatch_some_hit_ge k d center scale
    target htarget _
  exact independentCauchy_region_uniform_entry
    d scale hscale region target boxes hboxes lower hminor hsubset center hc

end ECRuntimeMOCO
