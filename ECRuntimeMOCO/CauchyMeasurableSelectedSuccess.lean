import ECRuntimeMOCO.CauchyMeasurableSelectedBatchLaw

/-!
# C2 / Stage 660: successful survivors under a normalized selection law

Stage 655 constructed a normalized pushforward measure for a measurable
survivor selector and bounded its target-failure probability. Here the
complement identity yields a quantitative target-success lower bound
*for the selected individual*, not merely for generated offspring.
Showing that the source paper's tournament selector satisfies the stated
retention interface remains an independent proof obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any measurable success-retaining selector inherits the independent
Cauchy batch's `1-(1-q)^k` target-success lower bound. -/
theorem cauchyMeasurableSelectedBatchLaw_success_ge
    (k d : Nat) (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : q ≤ independentTranslatedCauchyLaw d center scale target)
    (select : (Fin k → RealPoint d) → RealPoint d)
    (hmeas : Measurable select)
    (hretain : ∀ batch : Fin k → RealPoint d,
      (∃ i : Fin k, batch i ∈ target) → select batch ∈ target) :
    1 - (1 - q) ^ k ≤
      cauchyMeasurableSelectedBatchLaw k d center scale select target := by
  letI : IsProbabilityMeasure
      (cauchyMeasurableSelectedBatchLaw k d center scale select) :=
    cauchyMeasurableSelectedBatchLaw_probability
      k d center scale select hmeas
  have hfail := cauchyMeasurableSelectedBatchLaw_failure_le
    k d center scale target htarget q hminor select hmeas hretain
  calc
    1 - (1 - q) ^ k ≤
        1 - cauchyMeasurableSelectedBatchLaw k d center scale select targetᶜ :=
      tsub_le_tsub_left hfail 1
    _ = cauchyMeasurableSelectedBatchLaw k d center scale select target := by
      have hcomp :
          cauchyMeasurableSelectedBatchLaw k d center scale select (targetᶜ)ᶜ =
            1 - cauchyMeasurableSelectedBatchLaw k d center scale select targetᶜ :=
        prob_compl_eq_one_sub htarget.compl
      simpa only [compl_compl] using hcomp.symm

end ECRuntimeMOCO
