import ECRuntimeMOCO.OneMinMaxActualRowPushforward
import ECRuntimeMOCO.OneMinMaxProjectedWholeChoiceRow

/-!
# M3-B6o — full stochastic lumpability of the real genotype SEMO row

Pass A. The Proof108-certified B6n equality first pushes the actual
`semoTransitionWeight` through `representedWeights` to a finite sum over
*all* genuine parent/coordinate choices, including rejected offspring.
The already certified B6m whole-choice row groups the very same choices
by offspring one-count. The missing mathematical equality follows by
finite double-sum interchange and the deterministic exact selector law
`oneMinMaxPopulation_weights_step`. Both self-loop/rejection mass and
mutation boundaries are retained; no canonical-representative assumption
or independent surrogate chain enters this argument.

Weight-unique real archives with equal represented weights then have
identical *actual projected genotype-kernel rows*. This closes the
formal-model stochastic lumpability gap if the new theorem passes HPC.
It does NOT establish that the published algorithm chooses the same
objective-equal representative/tie rule or initial distribution.

Pass B. Reuse the three audited SEMO results above, Mathlib Finset sums,
filter-card counting, and `ECRuntime.oneCount_le`. All new declarations
are pending frozen-type compilation and transitive axiom checks.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The pushforward of the genuine genotype-level SEMO transition row
is *exactly* the objective-weight-indexed complete choice row, even on
empty or dimension-zero raw rows (both have zero mass there). -/
theorem oneMinMax_actualProjectedTransition_eq_wholeChoiceRow {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxActualProjectedTransition population nextWeights =
      oneMinMaxProjectedWholeChoiceRow population nextWeights := by
  classical
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  let W : Finset Nat := representedWeights population
  have hgroup (weight : Nat) :
      (∑ parent ∈ population,
        ((Finset.univ.filter (fun i : Fin n =>
          ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real)) /
          ((population.card : Real) * (n : Real)) =
      ∑ parent ∈ population, ∑ i : Fin n,
        if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0 := by
    calc
      _ = (∑ parent ∈ population,
        ((Finset.univ.filter (fun i : Fin n =>
          ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real)) * c := by
            dsimp [c]
            ring
      _ = ∑ parent ∈ population,
        ((Finset.univ.filter (fun i : Fin n =>
          ECRuntime.oneCount (oneBitOffspring parent i) = weight)).card : Real) * c := by
            rw [Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro parent _
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          mul_zero, add_zero]
  have hpoint (parent : ECRuntime.BitString n) (i : Fin n) :
      (∑ weight ∈ Finset.range (n + 1),
        if insert weight W = nextWeights then
          (if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0)
        else 0) =
      if insert (ECRuntime.oneCount (oneBitOffspring parent i)) W = nextWeights
      then c else 0 := by
    let wt := ECRuntime.oneCount (oneBitOffspring parent i)
    have hwt : wt ∈ Finset.range (n + 1) := by
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (ECRuntime.oneCount_le (oneBitOffspring parent i)))
    calc
      _ = ∑ weight ∈ Finset.range (n + 1),
        if weight = wt then
          (if insert weight W = nextWeights then c else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro weight _
            by_cases hw : weight = wt <;>
              by_cases he : insert weight W = nextWeights <;>
              simp [wt, hw, he, eq_comm]
      _ = _ := by simp [hwt, wt]
  have hwhole : oneMinMaxProjectedWholeChoiceRow population nextWeights =
      ∑ weight ∈ Finset.range (n + 1), ∑ parent ∈ population, ∑ i : Fin n,
        if insert weight W = nextWeights then
          (if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0)
        else 0 := by
    unfold oneMinMaxProjectedWholeChoiceRow
    apply Finset.sum_congr rfl
    intro weight _
    dsimp only [W]
    by_cases he : insert weight (representedWeights population) = nextWeights
    · simp only [if_pos he]
      exact hgroup weight
    · simp [he]
  have hswap :
      (∑ weight ∈ Finset.range (n + 1), ∑ parent ∈ population, ∑ i : Fin n,
        if insert weight W = nextWeights then
          (if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0)
        else 0) =
      ∑ parent ∈ population, ∑ i : Fin n,
        ∑ weight ∈ Finset.range (n + 1),
          if insert weight W = nextWeights then
            (if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0)
          else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro parent _
    rw [Finset.sum_comm]
  calc
    oneMinMaxActualProjectedTransition population nextWeights =
        ∑ parent ∈ population, ∑ i : Fin n,
          if insert (ECRuntime.oneCount (oneBitOffspring parent i)) W =
              nextWeights then c else 0 := by
      rw [oneMinMax_actualProjectedTransition_eq_choiceMass]
      apply Finset.sum_congr rfl
      intro parent _
      apply Finset.sum_congr rfl
      intro i _
      rw [oneMinMaxPopulation_weights_step]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
        ∑ weight ∈ Finset.range (n + 1),
          if insert weight W = nextWeights then
            (if ECRuntime.oneCount (oneBitOffspring parent i) = weight then c else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro parent _
      apply Finset.sum_congr rfl
      intro i _
      exact (hpoint parent i).symm
    _ = _ := by rw [← hswap, ← hwhole]

/-- Complete weight-lumpability of the actual genotype transition:
weight-unique archives with the same represented weights have identical
*pushforward* transition masses, including all rejected-mutation loops. -/
theorem oneMinMax_actualProjectedTransition_eq_of_weightUnique {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxActualProjectedTransition p nextWeights =
      oneMinMaxActualProjectedTransition q nextWeights := by
  rw [oneMinMax_actualProjectedTransition_eq_wholeChoiceRow,
    oneMinMax_actualProjectedTransition_eq_wholeChoiceRow]
  exact oneMinMax_projectedWholeChoiceRow_eq p q hp hq hweights nextWeights

end ECRuntimeMOCO
