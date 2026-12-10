import ECRuntimeMOCO.OneMinMaxSourceGenotypeKernel

/-!
M3-B6s — source Algorithm 1 genotype Markov chain, not the model chain.

Pass A: the actual strict/weak tie-replacement source row is normalized on
nonempty archives for positive dimension (owner-HPC-certified Proof118).
Totalize only degenerate rows as self-loops to obtain a stochastic finite
matrix. Moreover every nonzero source successor of a weight-unique archive
is weight-unique: every source choice preserves the invariant, and the
normalized row is a finite nonnegative sum of those choices. This is the
needed all-time invariant for the source projected path-law coupling.

Pass B: reuse the certified Proof118 exact source row normalization and
Proof118 source selection uniqueness, and the audited totalization pattern
from `OneMinMaxStochasticMatrix`. Path-law equality is still open.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- True source genotype kernel, with absorbing totalization only outside
valid Algorithm 1 states. It need NOT equal the model genotype kernel. -/
noncomputable def oneMinMaxSourceTotalTransition {n : Nat} :
    ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)) := by
  classical
  exact fun population next =>
    if population.Nonempty ∧ 0 < n then
      oneMinMaxSourceTransitionWeight population next
    else if next = population then 1 else 0

/-- Genuine original Algorithm 1 source rows define a stochastic matrix. -/
theorem oneMinMaxSourceTotalTransition_stochastic {n : Nat} :
    ECRuntime.IsStochastic
      (oneMinMaxSourceTotalTransition (n := n)) := by
  classical
  constructor
  · intro population next
    by_cases hvalid : population.Nonempty ∧ 0 < n
    · simpa [oneMinMaxSourceTotalTransition, hvalid] using
        oneMinMax_sourceTransitionWeight_nonneg population next
    · simp only [oneMinMaxSourceTotalTransition, if_neg hvalid]
      split_ifs <;> norm_num
  · intro population
    by_cases hvalid : population.Nonempty ∧ 0 < n
    · simpa only [oneMinMaxSourceTotalTransition, if_pos hvalid] using
        oneMinMax_sourceTransitionWeight_row_sum_one population
          hvalid.1 hvalid.2
    · simp [oneMinMaxSourceTotalTransition, hvalid]

/-- The totalization has no effect on a genuine source algorithm state. -/
theorem oneMinMaxSourceTotalTransition_valid_row {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    oneMinMaxSourceTotalTransition population next =
      oneMinMaxSourceTransitionWeight population next := by
  simp [oneMinMaxSourceTotalTransition, hpop, hn]

/-- Every positive-weight transition from a weight-unique source archive
preserves exactly the source archive uniqueness invariant. -/
theorem oneMinMax_sourceTransitionWeight_positive_preserves_weightUnique
    {n : Nat} (population next : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population)
    (hweight : oneMinMaxSourceTransitionWeight population next ≠ 0) :
    oneMinMaxWeightUnique next := by
  classical
  by_contra hbad
  have hzero : oneMinMaxSourceTransitionWeight population next = 0 := by
    unfold oneMinMaxSourceTransitionWeight
    apply Finset.sum_eq_zero
    intro parent hp
    apply Finset.sum_eq_zero
    intro index hi
    have hneq :
        oneMinMaxSourceStrictSelect population
          (oneBitOffspring parent index) ≠ next := by
      intro heq
      apply hbad
      rw [← heq]
      exact oneMinMax_sourceStrictSelect_preserves_weightUnique
        population (oneBitOffspring parent index) hunique
    simp [hneq]
  exact hweight hzero

/-- The total source Markov kernel preserves archive uniqueness along
all genuine nonzero steps, including its degenerate absorbing rows. -/
theorem oneMinMaxSourceTotalTransition_preserves_weightUnique
    {n : Nat} (population next : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population)
    (hweight : oneMinMaxSourceTotalTransition population next ≠ 0) :
    oneMinMaxWeightUnique next := by
  classical
  by_cases hvalid : population.Nonempty ∧ 0 < n
  · have hraw : oneMinMaxSourceTransitionWeight population next ≠ 0 := by
      simpa [oneMinMaxSourceTotalTransition, hvalid] using hweight
    exact oneMinMax_sourceTransitionWeight_positive_preserves_weightUnique
      population next hunique hraw
  · have hsame : next = population := by
      by_contra hne
      apply hweight
      simp [oneMinMaxSourceTotalTransition, hvalid, hne]
    rw [hsame]
    exact hunique

end ECRuntimeMOCO
