import ECRuntimeMOCO.OneMinMaxProjectedWholeChoiceRow
import ECRuntimeMOCO.OneMinMaxStochasticMatrix

/-!
# M3-B6n — exact pushforward of the genuine genotype SEMO transition

Pass A. The existing B6m result compares *grouped uniform parent/bit
choices*. To conclude Markov lumpability we must first prove that grouping
those choices is exactly the projection of the original genotype-level
`semoTransitionWeight` over ALL possible successor archives, rather than
a convenient surrogate. The identity below is a finite law-of-total-
probability reindexing. It includes rejected offspring and the self-loop,
requires no assumption of canonical representatives, and preserves the
original `semoSelect oneMinMax` event. It is valid for every input (even
when its raw row is not normalized). The remaining step is to identify
this double sum with B6m's weight-indexed whole-choice row using the
certified `oneMinMaxPopulation_weights_step`.

Pass B. Reuse exact `semoTransitionWeight` and Mathlib's `Finset.sum_comm`
and sum-over-equality simplification. Candidate, not a certified source
paper theorem until HPC compilation/type/transitive axiom audit succeeds.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The original genotype-level SEMO transition mass pushed forward to an
objective-weight archive, summing *every* resulting genotype population. -/
noncomputable def oneMinMaxActualProjectedTransition {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if representedWeights next = nextWeights then
      semoTransitionWeight oneMinMax population next else 0

/-- Pushforward of the *actual* genotype transition is exactly the uniform
parent/bit choice event after genuine Pareto selection, including rejected
and tied candidates. No assumption about the archive structure is needed. -/
theorem oneMinMax_actualProjectedTransition_eq_choiceMass {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxActualProjectedTransition population nextWeights =
      ∑ parent ∈ population, ∑ i : Fin n,
        if representedWeights (semoSelect oneMinMax population
          (oneBitOffspring parent i)) = nextWeights then
          1 / ((population.card : Real) * (n : Real)) else 0 := by
  classical
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  have hsingle (chosen : Finset (ECRuntime.BitString n)) :
      (∑ next : Finset (ECRuntime.BitString n),
        if representedWeights next = nextWeights then
          (if chosen = next then c else 0) else 0) =
      if representedWeights chosen = nextWeights then c else 0 := by
    calc
      _ = ∑ next : Finset (ECRuntime.BitString n),
          if next = chosen then
            (if representedWeights next = nextWeights then c else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro next _
        by_cases hsel : chosen = next <;>
          by_cases hw : representedWeights next = nextWeights <;>
          simp [hsel, hw, eq_comm]
      _ = _ := by simp
  unfold oneMinMaxActualProjectedTransition
  calc
    (∑ next : Finset (ECRuntime.BitString n),
      if representedWeights next = nextWeights then
        semoTransitionWeight oneMinMax population next else 0) =
      ∑ next : Finset (ECRuntime.BitString n),
        ∑ parent ∈ population, ∑ i : Fin n,
          if representedWeights next = nextWeights then
            (if semoSelect oneMinMax population (oneBitOffspring parent i) = next
              then c else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro next _
      by_cases h : representedWeights next = nextWeights
      · simp only [if_pos h]
        rfl
      · simp [h]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
        ∑ next : Finset (ECRuntime.BitString n),
          if representedWeights next = nextWeights then
            (if semoSelect oneMinMax population (oneBitOffspring parent i) = next
              then c else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro parent _
      rw [Finset.sum_comm]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
        if representedWeights (semoSelect oneMinMax population
          (oneBitOffspring parent i)) = nextWeights then c else 0 := by
      apply Finset.sum_congr rfl
      intro parent _
      apply Finset.sum_congr rfl
      intro i _
      exact hsingle _
    _ = _ := rfl

end ECRuntimeMOCO
