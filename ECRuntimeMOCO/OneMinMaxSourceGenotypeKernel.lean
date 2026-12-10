import ECRuntimeMOCO.OneMinMaxSourceProjectedChoiceRow
import ECRuntimeMOCO.OneMinMaxStochasticMatrix

/-!
M3-B6r — the genuine source genotype transition and its observable law.

Pass A. The original one-bit OneMinMax SEMO draws a parent uniformly,
flips one uniform coordinate, and selects using the source's strict/weak
replacement policy. The latter is NOT the repository's certified semoSelect:
equal-objective offspring replace their representative. The raw transition
below records the genuine *genotype* state, including all self-loop and
replacement events, rather than substituting a weight-level proxy.

Finite-sum reindexing proves its complete weight pushforward is precisely
the already developed source choice row (B6q). For nonempty populations in
positive dimension its rows sum to one, by counting every parent/bit draw
once; the degenerate rows are totalized only outside the algorithm's valid
domain. This closes the literal source transition-definition dependency,
subject to owner-HPC verification. Remaining after certification: prove
path-law lumpability from source initialization and transfer hitting times
and evaluation accounting. None of those is assumed here.

Pass B. Reuse the approved source selection B6p and B6q, the certified
finite `TransitionMatrix` type and the audited `SEMOUniformKernelNormalization`
finite-sum pattern, and Mathlib `Finset.sum_comm` / `Finset.sum_ite_eq`.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The actual Algorithm 1 genotype-level one-bit transition, including
objective-equal representative replacement. Valid rows have mass one;
invalid empty-population/zero-dimension rows have mass zero. -/
noncomputable def oneMinMaxSourceTransitionWeight {n : Nat}
    (population next : Finset (ECRuntime.BitString n)) : Real := by
  classical
  exact ∑ parent ∈ population, ∑ i : Fin n,
    if oneMinMaxSourceStrictSelect population (oneBitOffspring parent i) = next
    then 1 / ((population.card : Real) * (n : Real)) else 0

/-- Source genotype transition is a nonnegative finite kernel weight. -/
theorem oneMinMax_sourceTransitionWeight_nonneg {n : Nat}
    (population next : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxSourceTransitionWeight population next := by
  classical
  unfold oneMinMaxSourceTransitionWeight
  apply Finset.sum_nonneg
  intro parent hp
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> positivity

/-- Every actual source parent/coordinate choice contributes to exactly
one genotype successor, so the real source row has total mass one. -/
theorem oneMinMax_sourceTransitionWeight_row_sum_one {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      oneMinMaxSourceTransitionWeight population next) = 1 := by
  classical
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  have hcard : 0 < population.card := Finset.card_pos.mpr hpop
  have hcardReal : (population.card : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hnReal : (n : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hdenom : ((population.card : Real) * (n : Real)) ≠ 0 :=
    mul_ne_zero hcardReal hnReal
  calc
    (∑ next : Finset (ECRuntime.BitString n),
        oneMinMaxSourceTransitionWeight population next) =
        ∑ parent ∈ population, ∑ i : Fin n, c := by
      simp only [oneMinMaxSourceTransitionWeight]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro parent hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      change (∑ next : Finset (ECRuntime.BitString n),
        if oneMinMaxSourceStrictSelect population (oneBitOffspring parent i) = next
        then c else 0) = c
      simp
    _ = ((population.card : Real) * (n : Real)) * c := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = 1 := by
      dsimp [c]
      field_simp [hdenom]

/-- This pushforward sums over all actual source successor *genotype*
archives, not over a substituted or assumed canonical process. -/
noncomputable def oneMinMaxSourceGenotypeProjectedTransition {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if representedWeights next = nextWeights then
      oneMinMaxSourceTransitionWeight population next else 0

/-- Actual source genotype kernel projected to objective weights equals
its uniform parent/coordinate choice row, even for tied replacements. -/
theorem oneMinMax_sourceGenotypeProjectedTransition_eq_choiceRow {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceGenotypeProjectedTransition population nextWeights =
      oneMinMaxSourceProjectedChoiceRow population nextWeights := by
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
  unfold oneMinMaxSourceGenotypeProjectedTransition
  calc
    (∑ next : Finset (ECRuntime.BitString n),
      if representedWeights next = nextWeights then
        oneMinMaxSourceTransitionWeight population next else 0) =
      ∑ next : Finset (ECRuntime.BitString n),
        ∑ parent ∈ population, ∑ i : Fin n,
          if representedWeights next = nextWeights then
            (if oneMinMaxSourceStrictSelect population (oneBitOffspring parent i) = next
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
            (if oneMinMaxSourceStrictSelect population (oneBitOffspring parent i) = next
              then c else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro parent _
      rw [Finset.sum_comm]
    _ = ∑ parent ∈ population, ∑ i : Fin n,
        if representedWeights (oneMinMaxSourceStrictSelect population
          (oneBitOffspring parent i)) = nextWeights then c else 0 := by
      apply Finset.sum_congr rfl
      intro parent _
      apply Finset.sum_congr rfl
      intro i _
      exact hsingle _
    _ = oneMinMaxSourceProjectedChoiceRow population nextWeights := rfl

/-- Genuine source genotype-to-weight row agrees with the verified model
only AFTER objective-weight projection; their genotype rows can differ. -/
theorem oneMinMax_sourceGenotypeProjectedTransition_eq_actual {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceGenotypeProjectedTransition population nextWeights =
      oneMinMaxActualProjectedTransition population nextWeights := by
  rw [oneMinMax_sourceGenotypeProjectedTransition_eq_choiceRow,
    oneMinMax_sourceProjectedChoiceRow_eq_actual]

end ECRuntimeMOCO
