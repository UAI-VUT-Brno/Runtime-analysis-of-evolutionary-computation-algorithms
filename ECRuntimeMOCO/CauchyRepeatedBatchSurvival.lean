import ECRuntimeMOCO.CauchyArbitraryBatchMonotonicity
import ECRuntimeMOCO.CauchySelectedUniformFailure

/-!
# C2 / Stage 615: exponential survival across target-elitist Cauchy batches

The verified product-Cauchy one-generation kernel provides a failure factor
at most `(1-q)^k` for any parent in the admissible region. If a future
source-faithful multi-generation selection kernel establishes the stated
conditional-survival recurrence, then the probability of no target hit in
t generations is at most `(1-q)^(k*t)`. The recurrence is a visible
hypothesis, not an undocumented independence assumption.
-/

namespace ECRuntimeMOCO

/-- The one-generation uniform selected-survivor failure certificate is
valid even when the parent already lies in the target. -/
theorem cauchy_batch_uniform_one_generation_failure
    (k d : Nat) (scale : NNReal)
    (region target : Set (RealPoint d))
    (htarget : MeasurableSet target) (q : ENNReal)
    (hminor : ∀ parent, parent ∈ region →
      q ≤ independentTranslatedCauchyLaw d parent scale target)
    (parent : RealPoint d) (hparent : parent ∈ region) :
    independentCauchyBatchLaw k d parent scale
      {batch | cauchyTargetElitistSelect parent target batch ∉ target} ≤
    (1 - q) ^ k := by
  exact independentCauchyBatch_selected_region_failure_le
    k d scale region target htarget q hminor parent hparent

/-- A multi-generation conditional-survival contraction gives a geometric
bound. The assumption must eventually be proved for the actual EP
survivor kernel, not inferred from independence of individual coordinates. -/
theorem cauchy_repeated_batches_survival_bound
    (k : Nat) (q : ENNReal) (survival : Nat → ENNReal)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t : Nat,
      survival (t + 1) ≤ (1 - q) ^ k * survival t)
    (t : Nat) :
    survival t ≤ (1 - q) ^ (k * t) := by
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
      calc
        survival (t + 1) ≤ (1 - q) ^ k * survival t := hstep t
        _ ≤ (1 - q) ^ k * (1 - q) ^ (k * t) :=
          mul_le_mul_right ih _
        _ = (1 - q) ^ (k * (t + 1)) := by
          rw [mul_add, mul_one, pow_add]
          ac_rfl

end ECRuntimeMOCO
