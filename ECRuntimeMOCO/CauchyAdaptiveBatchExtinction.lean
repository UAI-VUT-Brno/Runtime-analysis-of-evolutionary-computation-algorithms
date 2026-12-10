import ECRuntimeMOCO.CauchyAdaptiveBatchSurvival
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C2 / Stage 625: cumulative-batch growth forces survival probability to zero

The certified adaptive-batch recurrence bounds non-hit mass by a power
whose exponent is the total number of generated Cauchy offspring.
For any unbounded cumulative offspring schedule and positive single-child
success minorant, Mathlib's geometric-power limit forces the non-hit
probability to vanish. This is a conditional statement about the survival
sequence, not a substituted proof for Zhang--Hu's full EP population kernel.
-/

open Filter

namespace ECRuntimeMOCO

/-- Conditional adaptive-batch survival, together with an unbounded
cumulative offspring count, implies convergence of non-hit probability
to zero. The source-faithful EP conditional recurrence remains explicit. -/
theorem cauchy_adaptive_survival_tendsto_zero
    (q : ENNReal) (hq : 0 < q)
    (batchSize : Nat → Nat) (survival : Nat → ENNReal)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t : Nat,
      survival (t + 1) ≤ (1 - q) ^ (batchSize t) * survival t)
    (hunbounded : Tendsto
      (fun t : Nat => ∑ i ∈ Finset.range t, batchSize i) atTop atTop) :
    Tendsto survival atTop (nhds 0) := by
  have hcontract : 1 - q < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hq)
  have hpower : Tendsto
      (fun k : Nat => (1 - q) ^ k) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcontract
  have hbound : ∀ t : Nat,
      survival t ≤ (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i) :=
    cauchy_adaptive_batches_survival_bound
      q batchSize survival hstart hstep
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := survival)
    (g := fun _ : Nat => (0 : ENNReal))
    (h := fun t : Nat => (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i))
    tendsto_const_nhds (hpower.comp hunbounded)
    (Filter.Eventually.of_forall (fun _ => bot_le))
    (Filter.Eventually.of_forall hbound)

end ECRuntimeMOCO
