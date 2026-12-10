import ECRuntimeMOCO.LOTZCanonicalInsertion
import ECRuntimeMOCO.OneMinMaxTransitionProbability

/-!
# M2 / E3, Stage 527: exact accepted LOTZ growth under uniform SEMO

For a population consisting of canonical LOTZ Pareto representatives, either
missing boundary neighbor is reached by a genuine one-bit SEMO choice. The
resulting state is *exactly* the insertion of a new canonical genotype; its
cardinality increases by one and its transition mass includes the uniform
parent/coordinate choice. The outstanding steps are preservation of the
canonical-interval invariant for all other mutations and summing the waiting
times needed for the source's cubic bound.
-/

namespace ECRuntimeMOCO

/-- Adding a canonical representative preserves canonical membership of
every selected parent. -/
theorem canonicalLOTZ_insert_preserves_family {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j) :
    ∀ parent ∈ insert (canonicalLOTZ n k) population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j := by
  classical
  intro parent hp
  rcases Finset.mem_insert.mp hp with hnew | hold
  · subst parent
    exact ⟨k, hk, rfl⟩
  · exact hcanonical parent hold

/-- A missing upper LOTZ endpoint can be inserted, increasing the actual
genotype-population size by exactly one with a quantified transition mass. -/
theorem canonicalLOTZ_upper_extension_mass_and_card {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n k ∈ population)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n (k + 1) ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      next = insert (canonicalLOTZ n (k + 1)) population ∧
      next.card = population.card + 1 ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next := by
  classical
  obtain ⟨choice, hstep⟩ := canonicalLOTZ_upper_legal_insert
    population k hk hparent hcanonical hfresh
  refine ⟨semoStep lotz population choice, hstep, ?_, ?_⟩
  · rw [hstep, Finset.card_insert_of_notMem hfresh]
  · exact semoTransitionWeight_ge_prescribed_choice lotz population choice

/-- The matching quantitative lower-endpoint extension has the same exact
one-genotype increase and uniform SEMO transition-mass contribution. -/
theorem canonicalLOTZ_lower_extension_mass_and_card {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n (k + 1) ∈ population)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      next = insert (canonicalLOTZ n k) population ∧
      next.card = population.card + 1 ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next := by
  classical
  obtain ⟨choice, hstep⟩ := canonicalLOTZ_lower_legal_insert
    population k hk hparent hcanonical hfresh
  refine ⟨semoStep lotz population choice, hstep, ?_, ?_⟩
  · rw [hstep, Finset.card_insert_of_notMem hfresh]
  · exact semoTransitionWeight_ge_prescribed_choice lotz population choice

end ECRuntimeMOCO
