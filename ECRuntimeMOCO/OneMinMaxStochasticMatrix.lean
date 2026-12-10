import ECRuntimeMOCO.OneMinMaxMissingPotential
import ECRuntimeMOCO.SEMOUniformKernelNormalization
import ECRuntime.AdditiveDrift

/-!
# M3 / Covantes Osuna et al., Stage 543: total stochastic SEMO matrix

The existing uniform-SEMO weight has unit row sum only for positive dimension
and a nonempty archive. To use `ECRuntime.additiveDrift_runtimeSup_le`
with its finite `TransitionMatrix`, we make degenerate rows absorbing while
leaving every valid algorithmic row *exactly* unchanged. Thus the finite
transition matrix is stochastic on its whole type, and subsequent drift
certificates can refer to actual `runtimeSup` rather than an informal
expected number of generations.
-/

namespace ECRuntimeMOCO

/-- Total finite-state transition matrix, agreeing with uniform SEMO on
valid states and making the empty or dimension-zero states absorbing. -/
noncomputable def semoTotalTransition {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat) :
    ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)) := by
  classical
  exact fun population next =>
    if population.Nonempty ∧ 0 < n then
      semoTransitionWeight fitness population next
    else if next = population then 1 else 0

/-- The completed SEMO matrix has nonnegative entries and unit row sums
on all states, including the deliberately absorbed degenerate rows. -/
theorem semoTotalTransition_stochastic {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat) :
    ECRuntime.IsStochastic (semoTotalTransition fitness) := by
  classical
  constructor
  · intro population next
    by_cases hvalid : population.Nonempty ∧ 0 < n
    · simpa [semoTotalTransition, hvalid] using
        semoTransitionWeight_nonneg fitness population next
    · simp only [semoTotalTransition, if_neg hvalid]
      split_ifs <;> norm_num
  · intro population
    by_cases hvalid : population.Nonempty ∧ 0 < n
    · simpa only [semoTotalTransition, if_pos hvalid] using
        semoTransitionWeight_row_sum_one fitness population
          hvalid.1 hvalid.2
    · simp [semoTotalTransition, hvalid]

/-- On a legitimate population in positive dimension, the completed model
is exactly the original SEMO transition law, entry by entry. -/
theorem semoTotalTransition_valid_row {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population next : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    semoTotalTransition fitness population next =
      semoTransitionWeight fitness population next := by
  simp [semoTotalTransition, hpop, hn]

/-- A zero-dimensional or empty SEMO population cannot leave itself in the
completed finite stochastic model. -/
theorem semoTotalTransition_degenerate_self {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (hinvalid : ¬ (population.Nonempty ∧ 0 < n)) :
    semoTotalTransition fitness population population = 1 := by
  simp [semoTotalTransition, hinvalid]

/-- The genuine OneMinMax SEMO matrix now directly inherits the certified
finite-state additive-drift runtime theorem. To obtain an unconditional
polynomial bound, it remains to prove the drift hypotheses for the verified
missing-weight potential on the reachable nonempty, weight-unique states. -/
theorem oneMinMaxSEMO_runtimeSup_le_of_drift {n : Nat}
    (target : Set (Finset (ECRuntime.BitString n)))
    [DecidablePred (fun population => population ∈ target)]
    (V : Finset (ECRuntime.BitString n) → Real) (delta : Real)
    (hdelta : 0 < delta)
    (hV : ∀ population, 0 ≤ V population)
    (hzero : ∀ population, population ∈ target → V population = 0)
    (hdrift : ∀ population, population ∉ target →
      delta ≤ ECRuntime.driftAt (semoTotalTransition oneMinMax)
        V population)
    (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax) target start ≤
      ENNReal.ofReal (ECRuntime.additiveDriftRuntime delta V start) := by
  exact ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition oneMinMax) target V delta
    (semoTotalTransition_stochastic oneMinMax)
    hdelta hV hzero hdrift start

end ECRuntimeMOCO
