import ECRuntimeMOCO.OneMinMaxAllBoundaryExpansionMass
import ECRuntimeMOCO.OneMinMaxOneBitNeighbors

/-!
# M3 / Proof 64: exact genuine-SEMO expansion choice mass

Pass A. Under the actual OneMinMax SEMO environmental selector, the
represented-weight set after a one-bit mutation is precisely the old set
with the offspring weight inserted. The objective-front cardinality grows
by one if and only if that offspring weight is new. A flipped zero bit
increases the weight by one; a flipped one bit decreases it by one.
Thus, on each *actual* uniformly chosen parent/bit pair, the success
indicator is exactly the sum of the two disjoint missing-neighbor
indicators. Summing these pointwise identities in the already verified
choice-level expansion formula proves an exact equality between the
true expansion probability and the complete boundary-choice mass.

This does NOT assume contiguous occupied weights; the equality also holds
for disconnected sets. For the source's singleton-start lower bound,
combine it later with the independently certified interval invariant,
weight-unique cardinality, and the exact endpoint-coordinate count.
The geometric waiting-time/Bellman runtime lower bound remains open.

Pass B. Reuse `oneMinMaxExpansionMass_eq_choice_sum`,
`oneMinMaxPopulation_weights_step`, verified bit-flip count identities,
and the existing `oneMinMaxAllBoundaryChoiceMass`. No proxy stochastic
kernel, unproved independence, or additional axiom is introduced.
Proof 65 source and exact-type checks succeeded with four unused-simp warnings;
Proof 66 removes those redundant arguments. The transitive axiom audit is
required before promotion.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Under the actual OneMinMax environmental selector, an accepted
increase in the represented-front size is exactly a previously unseen
one-bit offspring weight. -/
theorem oneMinMax_choice_expands_iff_new_weight {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) (i : Fin n) :
    (representedWeights
      (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
        (representedWeights population).card + 1 ↔
      ECRuntime.oneCount (oneBitOffspring parent i) ∉
        representedWeights population := by
  classical
  rw [oneMinMaxPopulation_weights_step]
  by_cases h : ECRuntime.oneCount (oneBitOffspring parent i) ∈
      representedWeights population
  · simp [h]
  · simp [h]

/-- Exact uniform-parent/bit probability of accepting an unseen OneMinMax
objective weight. Every legal successful coordinate is counted once;
no assumption of interval occupation is required. -/
theorem oneMinMaxExpansionMass_eq_allBoundaryChoiceMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    oneMinMaxExpansionMass population =
      oneMinMaxAllBoundaryChoiceMass population := by
  classical
  rw [oneMinMaxExpansionMass_eq_choice_sum]
  unfold oneMinMaxAllBoundaryChoiceMass
  apply Finset.sum_congr rfl
  intro parent _hp
  apply Finset.sum_congr rfl
  intro i _hi
  -- `rw` cannot rewrite an `if` condition through a proposition equivalence:
  -- its decidability proof depends on the original proposition. Split the
  -- Boolean event instead; the frozen theorem type is unchanged.
  have hiff := oneMinMax_choice_expands_iff_new_weight population parent i
  cases hbit : parent i with
  | false =>
      have hweight :
          ECRuntime.oneCount (oneBitOffspring parent i) =
            ECRuntime.oneCount parent + 1 := by
        simpa [oneBitOffspring] using
          ECRuntime.oneCount_mutate_single_of_false parent i hbit
      have hiff' :
          (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 ↔
            ECRuntime.oneCount parent + 1 ∉ representedWeights population := by
        simpa only [hweight] using hiff
      by_cases hnew : ECRuntime.oneCount parent + 1 ∉ representedWeights population
      · have hexp := hiff'.mpr hnew
        simp [hnew, hexp]
      · have hexp : ¬ (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 := by
          exact fun h => hnew (hiff'.mp h)
        simp [hnew, hexp]
  | true =>
      have hweight :
          ECRuntime.oneCount (oneBitOffspring parent i) =
            ECRuntime.oneCount parent - 1 := by
        have hh : ECRuntime.oneCount (oneBitOffspring parent i) + 1 =
            ECRuntime.oneCount parent := by
          simpa [oneBitOffspring] using
            ECRuntime.oneCount_mutate_single_of_true parent i hbit
        omega
      have hiff' :
          (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 ↔
            ECRuntime.oneCount parent - 1 ∉ representedWeights population := by
        simpa only [hweight] using hiff
      by_cases hnew : ECRuntime.oneCount parent - 1 ∉ representedWeights population
      · have hexp := hiff'.mpr hnew
        simp [hnew, hexp]
      · have hexp : ¬ (representedWeights
            (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
              (representedWeights population).card + 1 := by
          exact fun h => hnew (hiff'.mp h)
        simp [hnew, hexp]

end ECRuntimeMOCO
