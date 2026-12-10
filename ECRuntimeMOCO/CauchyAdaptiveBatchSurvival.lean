import ECRuntimeMOCO.CauchyRepeatedBatchSurvival

/-!
# C2 / Stage 620: adaptive batch-size survival under actual per-step bounds

The earlier `k*t` bound assumes a constant offspring count k.  A
population-based evolutionary programming schedule can choose differing
batch sizes each generation. Conditional on a valid per-generation
survival recurrence for its source-faithful selection kernel, the exact
failure exponent is the cumulative number of generated offspring.
No independence of entire generations is asserted here.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Variable batch sizes give a survival bound controlled by the cumulative
number of offspring generated up to time t. The conditional failure
recurrence is an explicit premise rather than an independence claim. -/
theorem cauchy_adaptive_batches_survival_bound
    (q : ENNReal) (batchSize : Nat → Nat)
    (survival : Nat → ENNReal)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t : Nat,
      survival (t + 1) ≤ (1 - q) ^ (batchSize t) * survival t)
    (t : Nat) :
    survival t ≤ (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i) := by
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
      calc
        survival (t + 1) ≤ (1 - q) ^ (batchSize t) * survival t :=
          hstep t
        _ ≤ (1 - q) ^ (batchSize t) *
              (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i) :=
          mul_le_mul_right ih _
        _ = (1 - q) ^ (∑ i ∈ Finset.range (t + 1), batchSize i) := by
          rw [Finset.sum_range_succ, pow_add]
          ac_rfl

end ECRuntimeMOCO
