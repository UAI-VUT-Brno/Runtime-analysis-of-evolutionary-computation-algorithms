import ECRuntimeMOCO.CauchySelectedExactSuccessLaw
import ECRuntimeMOCO.CauchySelectedUniformBatch
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# C2 / Zhang--Hu (2015), Stage 595

For the explicitly defined target-elitist Cauchy batch operator, a
strictly positive single-offspring target minorant gives a strictly
positive selected-survivor hit probability as soon as k > 0. The complete
paper's comparison/selection kernel and its measurability are still open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any parent in the admissible region has a strictly positive
selected-survivor success probability, provided the batch is nonempty
and the Cauchy one-offspring target minorant is strictly positive. -/
theorem independentCauchyBatch_selected_region_success_pos
    (k d : Nat) (hk : 0 < k) (scale : NNReal)
    (region target : Set (RealPoint d))
    (htarget : MeasurableSet target)
    (q : ENNReal) (hq : 0 < q)
    (hminor : ∀ parent, parent ∈ region →
      q ≤ independentTranslatedCauchyLaw d parent scale target)
    (parent : RealPoint d) (hregion : parent ∈ region) :
    0 < independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∈ target} := by
  have hcontract : 1 - q < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hq)
  have hpow : (1 - q) ^ k < (1 : ENNReal) :=
    pow_lt_one₀ (bot_le : (0 : ENNReal) ≤ 1 - q) hcontract (by omega)
  have hlower : (0 : ENNReal) < 1 - (1 - q) ^ k :=
    tsub_pos_of_lt hpow
  exact lt_of_lt_of_le hlower
    (independentCauchyBatch_selected_region_success_ge
      k d scale region target htarget q hminor parent hregion)

/-- A target-elitist parent already inside the target never fails,
independently of its batch law. -/
theorem independentCauchyBatch_selected_failure_zero_of_parent_hit
    (k d : Nat) (scale : NNReal) (parent : RealPoint d)
    (target : Set (RealPoint d)) (hparent : parent ∈ target) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} = 0 := by
  have hset :
      {batch : Fin k → RealPoint d |
        cauchyTargetElitistSelect parent target batch ∉ target} =
      (∅ : Set (Fin k → RealPoint d)) := by
    ext batch
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hfail
    exact hfail
      (cauchyTargetElitistSelect_parent_success parent target batch hparent)
  rw [hset]
  simp

end ECRuntimeMOCO
