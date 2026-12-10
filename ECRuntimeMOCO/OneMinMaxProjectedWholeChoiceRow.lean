import ECRuntimeMOCO.OneMinMaxProjectedNewWeightProbability
import ECRuntimeMOCO.OneMinMaxArchiveMutationMassInvariant

/-!
# M3-B6m — entire objective-projected uniform mutation row

Mathematical pass A. In the *genuine genotype-level SEMO operator*,
`oneMinMaxPopulation_weights_step` says that the next represented objective
weight set is `insert offspringWeight oldWeights`, even when an offspring
is rejected (then the weight was already represented). For a legal archive,
the full projected row can therefore be indexed by all possible actual
one-bit offspring weights 0,...,n, not merely by missing weights. Each
weight contributes its exact aggregate real parent/coordinate choice count
scaled by the actual uniform parent/bit denominator. In particular, the
self-loop (rejected offspring) is INCLUDED, as are boundaries and n=0.

On the degenerate `n=0` or empty-population inputs the definition is a
zero row, not a normalized Markov row; the normal interpretation requires
`0 < n` and a nonempty archive.

The previously HPC-certified `oneMinMax_archive_oneBitTargetCount_eq`
and `oneMinMaxWeightUnique_card_eq` prove that every such complete row is
invariant under exchanging genotype representatives of identical weights.
Unlike the previous missing-weight theorem this includes all self-loops.

This theorem is a full *uniform parent/bit choice row* identity, not yet
an explicit pushforward statement about `semoTransitionWeight` summed over
genotype successor archives. That final finite-sum reindexing and the
published objective-tie policy remain source-correspondence obligations;
no proxy dynamics or unverified algorithm-specific hypotheses are used.

Pass B. Finset.sum_congr, certified aggregate one-bit offspring counts,
and the certified bijection of weight-unique parents. Pending HPC.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Complete normalized objective-projected one-bit choice row of actual
SEMO, grouping every parent/bit choice by its offspring objective weight.
When a weight is already present, its event contributes to the self-loop. -/
noncomputable def oneMinMaxProjectedWholeChoiceRow {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) : Real :=
  ∑ weight ∈ Finset.range (n + 1),
    if insert weight (representedWeights population) = nextWeights then
      (∑ parent ∈ population,
        ((Finset.univ.filter (fun i : Fin n =>
          ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real)) /
          ((population.card : Real) * (n : Real))
    else 0

/-- Weight-equivalent actual SEMO archives have identical *complete*
normalized offspring-weight rows, including rejected mutations/self-loops. -/
theorem oneMinMax_projectedWholeChoiceRow_eq {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxProjectedWholeChoiceRow p nextWeights =
      oneMinMaxProjectedWholeChoiceRow q nextWeights := by
  classical
  have hcard : p.card = q.card := by
    rw [oneMinMaxWeightUnique_card_eq p hp,
      oneMinMaxWeightUnique_card_eq q hq, hweights]
  unfold oneMinMaxProjectedWholeChoiceRow
  apply Finset.sum_congr rfl
  intro weight _
  have hcondition :
      insert weight (representedWeights p) = nextWeights ↔
      insert weight (representedWeights q) = nextWeights := by
    rw [hweights]
  by_cases htarget : insert weight (representedWeights p) = nextWeights
  · have htargetQ := hcondition.mp htarget
    simp only [htarget, htargetQ, ↓reduceIte]
    have hcount := oneMinMax_archive_oneBitTargetCount_eq
      p q hp hq hweights weight
    have hcast := congrArg (fun z : Nat => (z : Real)) hcount
    have hreal :
        (∑ parent ∈ p,
          ((Finset.univ.filter (fun i : Fin n =>
            ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real)) =
        (∑ parent ∈ q,
          ((Finset.univ.filter (fun i : Fin n =>
            ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real)) := by
      simpa only [Nat.cast_sum] using hcast
    rw [hreal, hcard]
  · have htargetQ : ¬ insert weight (representedWeights q) = nextWeights := by
      intro h
      exact htarget (hcondition.mpr h)
    simp only [htarget, htargetQ, ↓reduceIte]

end ECRuntimeMOCO
