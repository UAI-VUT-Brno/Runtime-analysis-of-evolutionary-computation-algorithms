import ECRuntimeMOCO.LOTZSourceTwoPhaseInvariant
import ECRuntimeMOCO.LOTZSourcePotentialBoundary

/-!
M2-B5s / Pass A: extend the true-source SEMO drift argument across the
pre-first-front singleton phase.  The source two-phase invariant proves that
all positive-probability successors of an initial nonfront singleton remain
singleton archives, including the step that enters the Pareto front.  Give
all genuinely reachable states the already certified cardinality potential
and irrelevant states zero.  Every prefront successor has the SAME budget,
so prefront one-step expected decrease is exactly zero, without assuming
independent residence times or a strong Markov handoff.

Pass B: use the certified true genotype transition, actual singleton-step
cardinality and positive successor closure.  This is an UNVERIFIED candidate;
it is NOT yet the global two-phase runtime lower theorem.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The source lower-bound potential across BOTH reachable SEMO phases.
Nonreachable archives have zero potential only for a global finite-state
additive-drift argument. -/
noncomputable def lotzSourceTwoPhasePotential (n : Nat)
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzSourceTwoPhaseState n population then
    lotzSourceLowerPotential n population.card else 0

/-- Genuine two-phase potential is nonnegative on the entire finite archive
state space.  No unverified uniform-accessibility assumption is used. -/
theorem lotzSourceTwoPhasePotential_nonneg (n : Nat)
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzSourceTwoPhasePotential n population := by
  classical
  by_cases hv : lotzSourceTwoPhaseState n population
  · have hcard : population.card ≤ n + 1 := by
      rcases hv with ⟨parent, hpop, _⟩ | ⟨lo, hi, hlo, hhi, hpop⟩
      · rw [hpop]
        simp
      · rw [hpop]
        exact canonicalLOTZInterval_card_le n lo hi hhi
    rw [lotzSourceTwoPhasePotential, if_pos hv]
    exact lotzSourceLowerPotential_nonneg n population.card hcard
  · simp [lotzSourceTwoPhasePotential, hv]

/-- Pre-front singleton and the very first Pareto singleton have identical
potential: the budget does not depend on the genotype or first-front
location. -/
theorem lotzSourceTwoPhasePotential_preFront_successor_eq
    {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (next : Finset (ECRuntime.BitString n))
    (hweight : semoTotalTransition lotz ({parent} : Finset _) next ≠ 0) :
    lotzSourceTwoPhasePotential n next =
      lotzSourceTwoPhasePotential n ({parent} : Finset _) := by
  classical
  have hstart : lotzSourceTwoPhaseState n
      ({parent} : Finset (ECRuntime.BitString n)) :=
    Or.inl ⟨parent, rfl, hpre⟩
  have hnext : lotzSourceTwoPhaseState n next :=
    lotzSourceTwoPhaseState_positive_successor n hn _ _ hstart hweight
  have hcard : next.card = 1 :=
    lotz_prePareto_singleton_kernel_successor_card
      parent next hn hpre hweight
  simp only [lotzSourceTwoPhasePotential, if_pos hstart, if_pos hnext]
  rw [hcard, Finset.card_singleton]

/-- Exact ZERO expected source-kernel drift before the first Pareto point.
In particular no independence assumption on first-front arrival is needed. -/
theorem lotzSourceTwoPhasePotential_preFront_drift_zero
    {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz ({parent} : Finset _) next *
        (lotzSourceTwoPhasePotential n ({parent} : Finset _) -
          lotzSourceTwoPhasePotential n next)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro next _
  by_cases hz : semoTotalTransition lotz
      ({parent} : Finset (ECRuntime.BitString n)) next = 0
  · simp [hz]
  · have heq := lotzSourceTwoPhasePotential_preFront_successor_eq
      parent hn hpre next hz
    rw [heq]
    simp

end ECRuntimeMOCO
