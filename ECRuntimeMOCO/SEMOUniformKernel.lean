import ECRuntimeMOCO.ArchiveInvariants

/-!
# Uniform SEMO transition weights (M2 and M3)

An exact finite transition-matrix specification: choose a parent uniformly
from the present genotype population, choose a coordinate uniformly from
`Fin n`, evaluate one mutated offspring, then apply environmental selection.
A distributional theorem requires the nonempty-population and positive-
dimension hypotheses, and is a separate open obligation.
-/

open scoped BigOperators

namespace ECRuntimeMOCO

/-- Exact single-step SEMO transition weight, from one finite genotype archive
 to a proposed next archive. An empty parent population or zero-dimensional
 search space yields zero weight and is not a stochastic row. -/
noncomputable def semoTransitionWeight {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population next : Finset (ECRuntime.BitString n)) : Real := by
  classical
  exact ∑ parent ∈ population, ∑ index : Fin n,
    if semoSelect fitness population (oneBitOffspring parent index) = next then
      1 / ((population.card : Real) * (n : Real)) else 0

/-- Uniform SEMO transition weights are nonnegative. -/
theorem semoTransitionWeight_nonneg {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population next : Finset (ECRuntime.BitString n)) :
    0 ≤ semoTransitionWeight fitness population next := by
  classical
  unfold semoTransitionWeight
  apply Finset.sum_nonneg
  intro parent hparent
  apply Finset.sum_nonneg
  intro index hindex
  split_ifs <;> positivity

/-- No parent can be chosen from an empty archive. -/
theorem semoTransitionWeight_empty {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (next : Finset (ECRuntime.BitString n)) :
    semoTransitionWeight fitness ∅ next = 0 := by
  simp [semoTransitionWeight]

end ECRuntimeMOCO
