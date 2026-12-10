import ECRuntimeMOCO.SEMOUniformKernel

/-!
# M2/M3: normalization of uniform SEMO population transitions

This candidate adds the missing stochastic-row certificate for nonempty
populations and positive bitstring dimension. The exact kernel is defined on
`Finset (BitString n)`, not merely the objective-vector archive. The special
empty-population and `n = 0` cases deliberately remain zero rows and are NOT
claimed to be probability distributions.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- SEMO selection always yields a nonempty genotype population if the
old population was nonempty. Hence the normalized transition law stays
inside the set of nonempty populations. -/
theorem semoSelect_nonempty {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) (hpop : population.Nonempty) :
    (semoSelect fitness population child).Nonempty := by
  classical
  by_cases h : ∃ parent ∈ population,
      weakDominates (fitness parent) (fitness child)
  · simpa [semoSelect, h] using hpop
  · simp [semoSelect, h]

/-- For a positive dimension and a nonempty population, uniform parent
selection followed by uniform one-coordinate mutation has total mass one.
The proof simply exchanges finite sums and uses the unique resulting archive
for each selected parent and coordinate. -/
theorem semoTransitionWeight_row_sum_one {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTransitionWeight fitness population next) = 1 := by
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
        semoTransitionWeight fitness population next) =
        ∑ parent ∈ population, ∑ index : Fin n, c := by
      simp only [semoTransitionWeight]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro parent hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro index hi
      change (∑ next : Finset (ECRuntime.BitString n),
        if semoSelect fitness population (oneBitOffspring parent index) = next
        then c else 0) = c
      simp
    _ = ((population.card : Real) * (n : Real)) * c := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = 1 := by
      dsimp [c]
      field_simp [hdenom]

end ECRuntimeMOCO
