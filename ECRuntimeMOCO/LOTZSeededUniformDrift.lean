import ECRuntimeMOCO.LOTZCanonicalExpectedDrift

/-!
# M2 / Stage 607: a dimension-only drift floor after the first canonical point

For an arbitrary actual SEMO population, cardinality is at most the number
of n-bit genotypes, even when residents are not on the LOTZ Pareto front.
Combining that finite-space bound with the seeded progress and actual drift
identity gives a uniform positive expected progress floor. This is weaker
than the published polynomial runtime, but supplies a genuine uniform
constant for a future seeded-state additive-drift runtime theorem.
The initial first-Pareto-point hitting phase is still open.
-/

namespace ECRuntimeMOCO

/-- No population of n-bit genotypes can exceed the cardinality of the
finite search space. This remains true off the canonical LOTZ path. -/
theorem lotzPopulation_card_le_univ {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    population.card ≤ Fintype.card (ECRuntime.BitString n) := by
  classical
  calc
    population.card ≤ (Finset.univ : Finset (ECRuntime.BitString n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (ECRuntime.BitString n) := Finset.card_univ

/-- The verified current-population-cardinality drift floor implies a
uniform, dimension-only floor for seeded, incomplete actual SEMO states.
No invariant that every genotype is Pareto-optimal is used. -/
theorem lotzMissingCanonicalReal_drift_ge_search_space {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hseed : ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    1 / ((Fintype.card (ECRuntime.BitString n) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := by
  have hpop : population.Nonempty := by
    obtain ⟨k, _, hk⟩ := hseed
    exact ⟨canonicalLOTZ n k, hk⟩
  have hcardpos : 0 < population.card := Finset.card_pos.mpr hpop
  have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hcardreal : (0 : Real) < (population.card : Real) := by
    exact_mod_cast hcardpos
  have hbound : (population.card : Real) ≤
      (Fintype.card (ECRuntime.BitString n) : Real) := by
    exact_mod_cast lotzPopulation_card_le_univ population
  have hspacepos : (0 : Real) <
      (Fintype.card (ECRuntime.BitString n) : Real) :=
    lt_of_lt_of_le hcardreal hbound
  have hsmall : (0 : Real) < (population.card : Real) * (n : Real) := by
    positivity
  have hlarge : (0 : Real) <
      (Fintype.card (ECRuntime.BitString n) : Real) * (n : Real) := by
    positivity
  have hmul : (population.card : Real) * (n : Real) ≤
      (Fintype.card (ECRuntime.BitString n) : Real) * (n : Real) :=
    mul_le_mul_of_nonneg_right hbound (le_of_lt hnreal)
  have hfloor :
      1 / ((Fintype.card (ECRuntime.BitString n) : Real) * (n : Real)) ≤
      1 / ((population.card : Real) * (n : Real)) := by
    apply (div_le_div_iff₀ hlarge hsmall).2
    simpa only [one_mul] using hmul
  exact hfloor.trans
    (lotzMissingCanonicalReal_drift_ge_seeded population hn hseed hmissing)

end ECRuntimeMOCO
