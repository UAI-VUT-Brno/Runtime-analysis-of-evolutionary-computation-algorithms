import ECRuntimeMOCO.RudolphFiniteStochasticDomination

/-!
# C1, Stage 494: geometric survival implies vanishing failure probability

This is the limit step behind Rudolph's complete convergence argument.
The result is scalar and reusable for arbitrary state spaces after a genuine
measurable Markov process supplies the conditional survival recursion.
It does not construct the general-space process or derive irreducibility.
-/

open Filter

namespace ECRuntimeMOCO

/-- Under a strictly positive uniform one-step success rate, every
nonnegative survival sequence satisfying the contraction recurrence tends
to zero. The proof reuses Mathlib's `tendsto_pow_atTop_nhds_zero_of_lt_one`. -/
theorem abstractSurvival_tendsto_zero
    (survival : Nat → Real) (delta : Real)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1)
    (hnonneg : ∀ t, 0 ≤ survival t)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t, survival (t + 1) ≤ (1 - delta) * survival t) :
    Tendsto survival atTop (nhds (0 : Real)) := by
  have hq0 : 0 ≤ 1 - delta := by linarith
  have hq1 : 1 - delta < 1 := by linarith
  have hpow : Tendsto (fun t : Nat => (1 - delta) ^ t)
      atTop (nhds (0 : Real)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  apply squeeze_zero
  · exact hnonneg
  · intro t
    exact abstractSurvival_le_geometric survival delta hdelta_le hstart hstep t
  · exact hpow

end ECRuntimeMOCO
