import ECRuntimeMOCO.OneMinMaxIntervalExactExpansionHazard
import ECRuntimeMOCO.OneMinMaxGuardedRuntime
import ECRuntimeMOCO.OneMinMaxHarmonicSelectionStep

/-!
# M3 / Proof 69: true-kernel missing-level transition law

Pass A. For any source-valid nonempty OneMinMax archive and n > 0,
positive transition mass comes from one legal parent/one-bit mutation.
The certified selector lemma says the number of missing objective levels
is unchanged or drops by precisely one. An actual one-level drop is
exactly a front-expanding transition: this is a finite-cardinality
identity, independent of any interval assumption. For an interval,
weight-unique archive, substitute the certified exact expansion mass
m/(n*(n+1-m)) to obtain the one-step *transition probability* of a
missing-level decrement. This is the source-faithful Markov-level
probability needed to develop the Bellman waiting-time equation. It is
not an assumption of independent geometric waits.

Pass B. Reuse `semoTransitionWeight_has_choice`,
`oneMinMaxMissingCount_select_eq_or_drop_one`,
`oneMinMax_interval_expansion_probability_missing`, and Mathlib's
finite-sum congruence and Presburger arithmetic. This is an independent
candidate: a failure of the separate kernel-invariance module cannot
suppress its compiler or axiom checks. No theorem here claims the full
published lower runtime bound.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- A positive-probability transition of the genuine SEMO kernel can
remove at most one missing objective level and cannot create missing
levels. No interval assumption is needed for this skip-free property. -/
theorem oneMinMax_missingCount_kernel_skipFree {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n)
    (hweight : semoTotalTransition oneMinMax population next ≠ 0) :
    oneMinMaxMissingCount next = oneMinMaxMissingCount population ∨
      oneMinMaxMissingCount next + 1 = oneMinMaxMissingCount population := by
  have hraw : semoTransitionWeight oneMinMax population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row oneMinMax population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hraw
  rw [← hnext]
  exact oneMinMaxMissingCount_select_eq_or_drop_one population
    (oneBitOffspring parent index)

/-- The actual normalized kernel probability of a one-level decrement
is exactly the certified all-next-state front-expansion probability. -/
theorem oneMinMax_missingCount_drop_mass_eq_expansion {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      if oneMinMaxMissingCount next + 1 = oneMinMaxMissingCount population
      then semoTotalTransition oneMinMax population next else 0) =
        oneMinMaxExpansionMass population := by
  classical
  unfold oneMinMaxExpansionMass
  apply Finset.sum_congr rfl
  intro next _
  have hpopCard := representedWeights_card_le population
  have hnextCard := representedWeights_card_le next
  have hequiv :
      (oneMinMaxMissingCount next + 1 = oneMinMaxMissingCount population) ↔
        (representedWeights next).card = (representedWeights population).card + 1 := by
    unfold oneMinMaxMissingCount
    omega
  rw [semoTotalTransition_valid_row oneMinMax population next hpop hn]
  by_cases hdrop : oneMinMaxMissingCount next + 1 = oneMinMaxMissingCount population
  · simp only [if_pos hdrop, if_pos (hequiv.mp hdrop)]
  · have hnot : ¬ ((representedWeights next).card =
        (representedWeights population).card + 1) := by
      intro hcard
      exact hdrop (hequiv.mpr hcard)
    simp only [if_neg hdrop, if_neg hnot]

/-- From any current valid interval archive, the actual SEMO probability
of decreasing the number of missing weights is exactly m/(n(n+1-m)),
where m is its current number of missing weights. This is a one-step
probability; no trajectory independence is being asserted. -/
theorem oneMinMax_interval_missingCount_drop_probability {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid population)
    (hinterval : oneMinMaxIntervalWeights population)
    (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      if oneMinMaxMissingCount next + 1 = oneMinMaxMissingCount population
      then semoTotalTransition oneMinMax population next else 0) =
        (oneMinMaxMissingCount population : Real) /
          (((n + 1 - oneMinMaxMissingCount population : Nat) : Real) *
            (n : Real)) := by
  rw [oneMinMax_missingCount_drop_mass_eq_expansion population hvalid.1 hn]
  exact oneMinMax_interval_expansion_probability_missing
    population hvalid.2 hinterval hn

end ECRuntimeMOCO
