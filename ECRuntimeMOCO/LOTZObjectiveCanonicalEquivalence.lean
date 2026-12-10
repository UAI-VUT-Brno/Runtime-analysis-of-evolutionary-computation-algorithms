import ECRuntimeMOCO.LOTZObjectiveFrontRuntime
import ECRuntimeMOCO.LOTZCanonicalUniqueness

/-!
# M2 / Stage 647: actual objective-front versus genotype-front equivalence

The source paper states its stopping target in objective space. A priori
`lotzFullObjectiveTarget` and canonical genotype coverage could differ
because genotype-to-objective maps are generally many-to-one. For LOTZ,
uniqueness of the maximal (k,n-k) vector proves the reverse inclusion,
removing a target-level gap independently of the initial-seeding problem.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- Every represented Pareto objective vector forces the corresponding
canonical genotype into the *actual* SEMO population. -/
theorem lotz_fullObjective_subset_fullCanonical {n : Nat} :
    (lotzFullObjectiveTarget (n := n)) ⊆ lotzFullCanonicalTarget := by
  classical
  intro population hfull
  change ∀ k : Nat, k ≤ n → canonicalLOTZ n k ∈ population
  intro k hk
  have hvec : (k, n - k) ∈ lotzImage population := hfull k hk
  obtain ⟨x, hx, hfit⟩ := Finset.mem_image.mp hvec
  have hweak : weakDominates (lotz x) (lotz (canonicalLOTZ n k)) := by
    rw [lotz_canonicalLOTZ n k hk, hfit]
    exact ⟨le_refl k, le_refl (n - k)⟩
  have heq := lotz_weak_dominates_canonical_eq n k hk x hweak
  simpa only [heq] using hx

/-- Full objective-space Pareto completion is *exactly* complete canonical
genotype coverage for LOTZ, even with arbitrary noncanonical residents. -/
theorem lotz_fullObjective_eq_fullCanonical {n : Nat} :
    (lotzFullObjectiveTarget (n := n)) = lotzFullCanonicalTarget := by
  apply Set.ext
  intro population
  constructor
  · intro h
    exact lotz_fullObjective_subset_fullCanonical h
  · intro h
    exact lotz_fullCanonical_subset_fullObjective h

/-- The two hitting-time specifications of the same actual SEMO transition
matrix agree identically, for every initial population (not only seeded). -/
theorem lotzSEMO_objective_and_canonical_runtime_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullObjectiveTarget population =
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget population := by
  rw [lotz_fullObjective_eq_fullCanonical]

end ECRuntimeMOCO
