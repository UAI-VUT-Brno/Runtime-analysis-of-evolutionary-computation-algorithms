import ECRuntimeMOCO.LOTZArbitraryPopulationProgress

/-!
# M2, Stage 597: event-level rather than single-transition progress

When the actual SEMO population contains at least one canonical LOTZ
point but still lacks part of the canonical front, a neighboring
canonical genotype can be generated and accepted. Sum the transition
weights of *every* population that improves the canonical coverage
potential. The resulting event has a positive quantitative lower bound
without assuming all residents are canonical or occupy an interval.
The first-canonical-point accessibility obligation remains open.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Total actual one-generation SEMO mass of strict improvements in the
number of missing canonical Pareto genotypes. -/
noncomputable def lotzStrictProgressMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if lotzMissingCanonicalCount next < lotzMissingCanonicalCount population
    then semoTransitionWeight lotz population next else 0

/-- A single strictly improving successor contributes its entire transition
mass to the strict-improvement event. -/
theorem lotzStrictProgressMass_ge_next {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hdrop : lotzMissingCanonicalCount next <
      lotzMissingCanonicalCount population) :
    semoTransitionWeight lotz population next ≤
      lotzStrictProgressMass population := by
  classical
  unfold lotzStrictProgressMass
  have hsingle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun next : Finset (ECRuntime.BitString n) =>
      if lotzMissingCanonicalCount next < lotzMissingCanonicalCount population
      then semoTransitionWeight lotz population next else 0)
    (fun next _ => by
      split_ifs
      · exact semoTransitionWeight_nonneg lotz population next
      · exact le_refl 0)
    (Finset.mem_univ next)
  simpa only [if_pos hdrop] using hsingle

/-- Every incomplete SEMO population with at least one canonical point
has positive event-level expansion mass, bounded below by the probability
of one actual parent/bit choice. No population-interval invariant. -/
theorem lotzStrictProgressMass_ge_of_seeded_incomplete {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hseed : ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      lotzStrictProgressMass population := by
  obtain ⟨next, hweight, hdrop⟩ :=
    lotz_any_partial_canonical_population_progress population hseed hmissing
  exact hweight.trans (lotzStrictProgressMass_ge_next population next hdrop)

end ECRuntimeMOCO
