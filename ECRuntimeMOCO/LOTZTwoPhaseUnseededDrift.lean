import ECRuntimeMOCO.LOTZTwoPhasePotentialBridge

/-!
# M2 / Proof 54: actual SEMO drift comparison for the unseeded phase

Pass A (mathematics): For every state P lacking the all-ones canonical
point, the already proposed phase-crossing inequality gives
D(P)-D(Q) <= V(P)-V(Q) for *every* successor Q, even across the phase
boundary. The normalized actual SEMO kernel assigns nonnegative weights.
Summing this inequality over all Q gives drift(D,P) <= drift(V,P),
without independence, stationary hitting states, or a seeded initial state.
On a nonempty LeadingOnes-unique unseeded state, the already compiled
uniform first-phase drift bound then transfers to V.

Pass B (Lean): Use `Finset.sum_le_sum`, the generic Mathlib-based
`driftAt_eq_sum_weighted_decrease`, `semoTotalTransition_stochastic`,
and the exact deficit-drift theorem in LOTZUnseededFirstCanonicalRuntime.
This bridge is compiler-pending until paper-local checks and transitive
transitive audit succeed. It is not a full-front runtime theorem.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Summing the pointwise phase-crossing inequality with nonnegative
*actual* SEMO transition weights transfers expected drift. -/
theorem lotz_twoPhasePotential_drift_ge_firstDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hbefore : ECRuntime.allOnes n ∉ population) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzFirstCanonicalRealDeficit population ≤
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhasePotential population := by
  classical
  have hpoint (next : Finset (ECRuntime.BitString n)) :
      semoTotalTransition lotz population next *
        (lotzFirstCanonicalRealDeficit population -
         lotzFirstCanonicalRealDeficit next) ≤
      semoTotalTransition lotz population next *
        (lotzTwoPhasePotential population - lotzTwoPhasePotential next) := by
    exact mul_le_mul_of_nonneg_left
      (lotz_twoPhasePotential_drop_ge_firstDeficit population next hbefore)
      ((semoTotalTransition_stochastic lotz).1 population next)
  rw [driftAt_eq_sum_weighted_decrease
        (semoTotalTransition lotz)
        (semoTotalTransition_stochastic lotz)
        lotzFirstCanonicalRealDeficit population,
      driftAt_eq_sum_weighted_decrease
        (semoTotalTransition lotz)
        (semoTotalTransition_stochastic lotz)
        lotzTwoPhasePotential population]
  exact Finset.sum_le_sum (fun next _ => hpoint next)

/-- Uniform genuine SEMO drift in the unseeded phase for the *combined*
potential, with no hypothetical independence of the phases. -/
theorem lotz_twoPhasePotential_unseeded_drift_ge_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hbefore : ECRuntime.allOnes n ∉ population) :
    (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzTwoPhasePotential population := by
  have hnotfinal : population ∉ lotzFirstCanonicalTarget := hbefore
  exact (lotz_firstCanonicalRealDeficit_drift_ge_uniform
    population hn hvalid hnotfinal).trans
    (lotz_twoPhasePotential_drift_ge_firstDeficit population hbefore)

end ECRuntimeMOCO
