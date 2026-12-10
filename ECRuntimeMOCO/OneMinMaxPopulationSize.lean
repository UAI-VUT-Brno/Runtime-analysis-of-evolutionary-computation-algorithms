import ECRuntimeMOCO.OneMinMaxExpansionMass

/-!
# M3, Stage 513: population size = number of represented weights

OneMinMax archives reject duplicate objective values and never remove a
previous representative when a new weight arrives. Thus weight-injectivity
of the genotype population is an invariant. Together with Mathlib's
`Finset.card_image_of_injOn` this bounds the number of uniformly sampled
parents by `n+1`, a crucial substitution into the SEMO progress probability.
-/

namespace ECRuntimeMOCO

/-- Distinct stored genotypes have distinct OneMinMax Hamming weights. -/
def oneMinMaxWeightUnique {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  Set.InjOn (fun x : ECRuntime.BitString n => ECRuntime.oneCount x)
    (↑population : Set (ECRuntime.BitString n))

/-- The SEMO selection operator preserves weight uniqueness, even when
a mutation is rejected. -/
theorem oneMinMaxWeightUnique_select {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hunique : oneMinMaxWeightUnique population) :
    oneMinMaxWeightUnique (semoSelect oneMinMax population child) := by
  classical
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · obtain ⟨parent, hp, hweight⟩ := Finset.mem_image.mp hseen
    rw [oneMinMaxPopulation_rejects_existing_weight population child
      ⟨parent, hp, hweight⟩]
    exact hunique
  · rw [oneMinMaxPopulation_new_weight_eq_insert population child hseen]
    change Set.InjOn
      (fun x : ECRuntime.BitString n => ECRuntime.oneCount x)
      (↑(insert child population) : Set (ECRuntime.BitString n))
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · rfl
      · exact False.elim (hseen (Finset.mem_image.mpr
          ⟨y, hy, heq.symm⟩))
    · rcases hy with rfl | hy
      · exact False.elim (hseen (Finset.mem_image.mpr
          ⟨x, hx, heq⟩))
      · exact hunique hx hy heq

/-- A weight-unique SEMO population has exactly one parent per represented
objective weight. This uses Mathlib's finite-set image cardinality theorem. -/
theorem oneMinMaxWeightUnique_card_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population) :
    population.card = (representedWeights population).card := by
  classical
  change population.card = (population.image ECRuntime.oneCount).card
  have himage : (population.image ECRuntime.oneCount).card =
      population.card :=
    Finset.card_image_of_injOn
      (s := population)
      (f := fun x : ECRuntime.BitString n => ECRuntime.oneCount x)
      hunique
  exact himage.symm

/-- Hence a legitimate weight-unique population always has at most `n+1`
selectable parents, independent of the number of possible genotypes. -/
theorem oneMinMaxWeightUnique_card_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population) :
    population.card ≤ n + 1 := by
  rw [oneMinMaxWeightUnique_card_eq population hunique]
  exact representedWeights_card_le population

end ECRuntimeMOCO
