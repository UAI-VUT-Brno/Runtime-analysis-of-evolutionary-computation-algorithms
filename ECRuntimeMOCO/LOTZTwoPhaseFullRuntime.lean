import ECRuntimeMOCO.LOTZTwoPhaseSeededDrift
import ECRuntime.AdditiveDrift

/-!
# M2 / Proof 55: single-potential full-front runtime certificate

Pass A (mathematics). The actual SEMO Markov chain preserves the nonempty,
LeadingOnes-unique invariant. The certified unseeded drift and the pending
seeded drift give a common lower bound q=1/[n(n+1)] for a piecewise potential
V=(n+1)+first-canonical deficit before hitting allOnes, and V=missing
canonical levels afterwards. The phase-transition inequality is already
verified. Guard this potential by zero on invalid (unreachable) populations;
the drift agrees with V at valid states because invalid successors have
zero transition mass. Add invalid states to an auxiliary target. Apply the
existing finite-state additive drift theorem, then transport runtime to
the genuine complete Pareto front using the closed invariant. No stopping-
time independence hypothesis is introduced. This proves an upper bound,
not the source paper's tight Theta(n^3) statement or first-phase O(n^2).

Pass B (Lean). Reuse Mathlib finite sums and the previously verified
closed-state runtime transport and additive drift certificate. This module
is downstream of the separately audited seeded drift candidate and awaits
the user's own compilation, exact theorem-pin, and transitive axiom audit.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- Extended target contains only unreachable invalid populations in
addition to the genuine complete canonical Pareto front. -/
def lotzTwoPhaseResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ lotzUnseededValid population ∨
    population ∈ lotzFullCanonicalTarget}

/-- Guarding the unified two-phase potential makes it globally
nonnegative even at invalid states. -/
noncomputable def lotzTwoPhaseGuardedPotential {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzUnseededValid population then lotzTwoPhasePotential population else 0

theorem lotz_twoPhaseGuardedPotential_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzTwoPhaseGuardedPotential population := by
  classical
  by_cases hv : lotzUnseededValid population
  · simpa only [lotzTwoPhaseGuardedPotential, if_pos hv] using
      lotz_twoPhasePotential_nonneg population
  · simp [lotzTwoPhaseGuardedPotential, hv]

theorem lotz_twoPhaseGuardedPotential_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ lotzTwoPhaseResolvedOrInvalid) :
    lotzTwoPhaseGuardedPotential population = 0 := by
  classical
  change ¬ lotzUnseededValid population ∨
    population ∈ lotzFullCanonicalTarget at htarget
  rcases htarget with hbad | hfull
  · simp [lotzTwoPhaseGuardedPotential, hbad]
  · by_cases hv : lotzUnseededValid population
    · simp only [lotzTwoPhaseGuardedPotential, if_pos hv]
      exact lotz_twoPhasePotential_zero_of_full population hfull
    · simp [lotzTwoPhaseGuardedPotential, hv]

/-- A closed unseeded invariant identifies the actual expected drifts
of the guarded and unguarded potentials. -/
theorem lotz_twoPhaseGuardedPotential_drift_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhaseGuardedPotential population =
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhasePotential population := by
  classical
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show lotzTwoPhaseGuardedPotential population =
      lotzTwoPhasePotential population from
      (by simp only [lotzTwoPhaseGuardedPotential, if_pos hvalid])]
  apply congrArg (fun z : Real => lotzTwoPhasePotential population - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz population next = 0
  · simp [hz]
  · have hnext := lotzUnseededValid_successor
      population next hn hvalid hz
    rw [show lotzTwoPhaseGuardedPotential next =
      lotzTwoPhasePotential next from
      (by simp only [lotzTwoPhaseGuardedPotential, if_pos hnext])]

/-- Genuine SEMO has uniform guarded expected drift until all
canonical LOTZ Pareto genotypes have been discovered. -/
theorem lotz_twoPhaseGuardedPotential_drift_ge_uniform {n : Nat}
    (hn : 0 < n) (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ lotzTwoPhaseResolvedOrInvalid) :
    (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhaseGuardedPotential population := by
  classical
  have hvalid : lotzUnseededValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hnotfull : population ∉ lotzFullCanonicalTarget := by
    intro hfull
    exact houtside (Or.inr hfull)
  rw [lotz_twoPhaseGuardedPotential_drift_eq_of_valid population hn hvalid]
  by_cases hones : ECRuntime.allOnes n ∈ population
  · exact lotz_twoPhasePotential_seeded_drift_ge_uniform
      population hn hvalid hones hnotfull
  · exact lotz_twoPhasePotential_unseeded_drift_ge_uniform
      population hn hvalid hones

/-- A full-front expected runtime upper certificate for actual LOTZ
SEMO from every nonempty, LeadingOnes-unique initial population.
This is not the published matching lower bound. -/
theorem lotzSEMO_unseeded_runtimeSup_fullCanonical_le_twoPhase {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : lotzUnseededValid start) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzTwoPhasePotential start) := by
  classical
  have hdenom : (0 : Real) <
      (((n + 1 : Nat) : Real) * (n : Real)) := by
    have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
    positivity
  have hpositive : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) :=
    one_div_pos.mpr hdenom
  have hbound := ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition lotz) lotzTwoPhaseResolvedOrInvalid
    lotzTwoPhaseGuardedPotential
    (1 / (((n + 1 : Nat) : Real) * (n : Real)))
    (semoTotalTransition_stochastic lotz)
    hpositive lotz_twoPhaseGuardedPotential_nonneg
    lotz_twoPhaseGuardedPotential_zero_on_target
    (lotz_twoPhaseGuardedPotential_drift_ge_uniform hn) start
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzUnseededValid q}) :
      (p ∈ lotzFullCanonicalTarget ↔
        p ∈ lotzTwoPhaseResolvedOrInvalid) := by
    change lotzUnseededValid p at hp
    change (p ∈ lotzFullCanonicalTarget) ↔
      (¬ lotzUnseededValid p ∨ p ∈ lotzFullCanonicalTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzUnseededValid q})
      (next : Finset (ECRuntime.BitString n))
      (hbad : next ∉ {q | lotzUnseededValid q}) :
      semoTotalTransition lotz p next = 0 := by
    change lotzUnseededValid p at hp
    change ¬ lotzUnseededValid next at hbad
    by_contra hnz
    exact hbad (lotzUnseededValid_successor p next hn hp hnz)
  have hsame := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzUnseededValid p}
    lotzFullCanonicalTarget lotzTwoPhaseResolvedOrInvalid
    hagrees hclosed start hstart
  have hbound_at_start :
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzTwoPhaseResolvedOrInvalid start ≤
      ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        lotzTwoPhasePotential start) := by
    simpa only [ECRuntime.additiveDriftRuntime,
      lotzTwoPhaseGuardedPotential, if_pos hstart] using hbound
  exact (le_of_eq hsame).trans hbound_at_start

end ECRuntimeMOCO
