import ECRuntimeMOCO.OneMinMaxSourceTotalStochastic

/-!
M3-B6t: literal Algorithm 1 source stochastic matrix has the SAME complete
one-step observed-weight distribution as the certified formal-model matrix
on genuine nonempty, positive-dimension states.

Pass A. The source and repository genotype-level stochastic matrices are
not equal because equal-objective offspring replace rather than reject. The
certified Proof118 source genotype pushforward sums all possible successor
archive genotypes. Proof119 certifies totalization and weight-unique source
transition support. On genuine states, totalization preserves the original
source row, so complete observable rows agree. This is the exact one-step
semantics required to apply finite-state Markov lumpability and then transfer
the source theorem's original initial evaluation count.

Pass B. Finite sum congruence and certified Proof118 pushforward, Proof119
source totalization; do not silently identify distinct genotype chains.
-/
namespace ECRuntimeMOCO
open scoped BigOperators

/-- Projection of the genuine source *total stochastic* genotype row to the
complete set of represented objective weights. -/
noncomputable def oneMinMaxSourceObservedRow {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (weights : Finset Nat) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if representedWeights next = weights then
      oneMinMaxSourceTotalTransition population next else 0

/-- The literal source matrix and the certified model have equal objective-
weight rows on valid source populations, but need not have equal genotype
transition rows. -/
theorem oneMinMaxSourceObservedRow_eq_actual {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (weights : Finset Nat) (hpop : population.Nonempty) (hn : 0 < n) :
    oneMinMaxSourceObservedRow population weights =
      oneMinMaxActualProjectedTransition population weights := by
  rw [← oneMinMax_sourceGenotypeProjectedTransition_eq_actual]
  unfold oneMinMaxSourceObservedRow oneMinMaxSourceGenotypeProjectedTransition
  apply Finset.sum_congr rfl
  intro next _
  by_cases hmatch : representedWeights next = weights
  · simp only [if_pos hmatch]
    exact oneMinMaxSourceTotalTransition_valid_row population next hpop hn
  · simp [hmatch]

/-- A genuine source genotype row with a valid incumbent is not altered by
totalization, even when the proposed genotype is replaced at an equal weight. -/
theorem oneMinMaxSourceObservedRow_eq_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (weights : Finset Nat) (hpop : population.Nonempty) (hn : 0 < n) :
    oneMinMaxSourceObservedRow population weights =
      oneMinMaxSourceProjectedChoiceRow population weights := by
  rw [oneMinMaxSourceObservedRow_eq_actual population weights hpop hn]
  exact (oneMinMax_sourceProjectedChoiceRow_eq_actual population weights).symm

end ECRuntimeMOCO
