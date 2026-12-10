import ECRuntimeMOCO.CauchyMeasurableSelectedSuccess
import ECRuntimeMOCO.CauchyBatchElitistSelection

/-!
# C2 / Stage 665: actual selected-law guarantee for a concrete variant

For the previously defined target-elitist Cauchy batch selector, the
abstract success-retention interface is already proved. Provided this
concrete selector is measurable, the normalized selected-offspring law
obeys the explicit geometric success bound. Proving measurability, and
formalizing the *published* EP tournament mechanism, remain open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A genuine selected-survivor probability bound for the concrete
noncomputable target-elitist variant, conditional only on its currently
unverified measurability and the single-offspring probability minorant. -/
theorem cauchyTargetElitist_measurable_success_ge
    (k d : Nat) (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : q ≤ independentTranslatedCauchyLaw d parent scale target)
    (hmeas : Measurable (cauchyTargetElitistSelect (k := k) parent target)) :
    1 - (1 - q) ^ k ≤
      cauchyMeasurableSelectedBatchLaw k d parent scale
        (cauchyTargetElitistSelect parent target) target := by
  exact cauchyMeasurableSelectedBatchLaw_success_ge
    k d parent scale target htarget q hminor
      (cauchyTargetElitistSelect parent target) hmeas
      (fun batch hhit =>
        cauchyTargetElitistSelect_batch_success parent target batch hhit)

end ECRuntimeMOCO
