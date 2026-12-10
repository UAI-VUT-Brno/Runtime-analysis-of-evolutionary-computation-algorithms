import ECRuntimeMOCO.CauchyAdaptiveBatchExtinction

/-!
# C2 / Stage 630: positive offspring batches force extinction of failures

A practical EP generation uses a positive finite number of offspring.
For such schedules, unbounded cumulative sampling need not be postulated:
it follows arithmetically. Combining this observation with the certified
adaptive Cauchy survival recurrence and Mathlib's geometric convergence
proves almost-sure eventual success of the modeled target-elitist scheme,
conditional only on the stated per-generation failure recurrence. The
source-faithful multi-parent EP survivor kernel is not replaced by this
one-parent target-elitist surrogate.
-/

open Filter

namespace ECRuntimeMOCO

/-- Every generation sampling at least one offspring guarantees that
the cumulative offspring count after t generations is at least t. -/
theorem cauchy_positive_batches_total_ge_time
    (batchSize : Nat → Nat)
    (hpositive : ∀ t : Nat, 0 < batchSize t) :
    ∀ t : Nat, t ≤ ∑ i ∈ Finset.range t, batchSize i := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ]
      have hp := hpositive t
      omega

/-- Positive batch counts imply the cumulative count tends to infinity.
No independence or stochastic approximation is used for this step. -/
theorem cauchy_positive_batches_total_tendsto_atTop
    (batchSize : Nat → Nat)
    (hpositive : ∀ t : Nat, 0 < batchSize t) :
    Tendsto (fun t : Nat => ∑ i ∈ Finset.range t, batchSize i)
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with t ht
  exact ht.trans (cauchy_positive_batches_total_ge_time
    batchSize hpositive t)

/-- If every generation uses a nonempty independent Cauchy offspring
batch and the conditional survival recurrence is valid, the probability
of not having selected a target point converges to zero. -/
theorem cauchy_positive_batches_survival_tendsto_zero
    (q : ENNReal) (hq : 0 < q)
    (batchSize : Nat → Nat) (hpositive : ∀ t, 0 < batchSize t)
    (survival : Nat → ENNReal)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t : Nat,
      survival (t + 1) ≤ (1 - q) ^ (batchSize t) * survival t) :
    Tendsto survival atTop (nhds 0) := by
  exact cauchy_adaptive_survival_tendsto_zero q hq
    batchSize survival hstart hstep
    (cauchy_positive_batches_total_tendsto_atTop batchSize hpositive)

end ECRuntimeMOCO
