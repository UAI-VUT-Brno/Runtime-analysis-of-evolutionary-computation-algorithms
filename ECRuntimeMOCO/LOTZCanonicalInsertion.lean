import ECRuntimeMOCO.LOTZCanonicalAcceptance

/-!
# M2, Stage 517: exact canonical SEMO extension, in both directions

The preceding proof only established that the new canonical LOTZ point
remains in the population. Here selection is shown to equal *insertion*:
no old canonical point is removed. This prepares interval-length dynamics
and the source paper's cubic waiting-time calculation. The invariant for
arbitrary trajectories before first hitting the Pareto front remains open.
-/

namespace ECRuntimeMOCO

/-- Adding a missing canonical LOTZ genotype to a population of canonical
front genotypes neither rejects the offspring nor removes any resident. -/
theorem canonicalLOTZ_fresh_select_eq_insert {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    semoSelect lotz population (canonicalLOTZ n k) =
      insert (canonicalLOTZ n k) population := by
  classical
  have hnodom := canonicalLOTZ_fresh_not_dominated
    population k hk hcanonical hfresh
  have hfilter : population.filter
      (fun parent => ¬ strictDominates
        (lotz (canonicalLOTZ n k)) (lotz parent)) = population := by
    apply Finset.filter_true_of_mem
    intro parent hp
    obtain ⟨j, hj, hparent⟩ := hcanonical parent hp
    subst parent
    intro hdom
    have heq : k = j :=
      (canonicalLOTZ_weakDominates_iff n k j hk hj).mp hdom.1
    subst j
    exact hdom.2 rfl
  simp [semoSelect, hnodom, hfilter]

/-- An accepted upper canonical transition adds exactly one genotype. -/
theorem canonicalLOTZ_upper_extension_exact {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n (k + 1) ∉ population) :
    semoSelect lotz population
      (oneBitOffspring (canonicalLOTZ n k) ⟨k, hk⟩) =
      insert (canonicalLOTZ n (k + 1)) population := by
  rw [canonicalLOTZ_flip_upper n k hk]
  exact canonicalLOTZ_fresh_select_eq_insert population (k + 1)
    (Nat.succ_le_of_lt hk) hcanonical hfresh

/-- The symmetric lower boundary transition is also accepted by inserting
exactly one new canonical Pareto genotype. -/
theorem canonicalLOTZ_lower_extension_exact {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    semoSelect lotz population
      (oneBitOffspring (canonicalLOTZ n (k + 1)) ⟨k, hk⟩) =
      insert (canonicalLOTZ n k) population := by
  rw [canonicalLOTZ_flip_lower n k hk]
  exact canonicalLOTZ_fresh_select_eq_insert population k
    (Nat.le_of_lt hk) hcanonical hfresh

/-- A present upper-boundary parent provides a *legal* SEMO choice whose
selection result is the old canonical archive plus its next front point. -/
theorem canonicalLOTZ_upper_legal_insert {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n k ∈ population)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n (k + 1) ∉ population) :
    ∃ choice : SEMOChoice population,
      semoStep lotz population choice =
        insert (canonicalLOTZ n (k + 1)) population := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n k, hparent, ⟨k, hk⟩⟩
  refine ⟨choice, ?_⟩
  simpa only [semoStep, choice] using
    (canonicalLOTZ_upper_extension_exact population k hk hcanonical hfresh)

/-- The dual legal parent choice adds the missing lower neighbor. -/
theorem canonicalLOTZ_lower_legal_insert {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n (k + 1) ∈ population)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    ∃ choice : SEMOChoice population,
      semoStep lotz population choice =
        insert (canonicalLOTZ n k) population := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n (k + 1), hparent, ⟨k, hk⟩⟩
  refine ⟨choice, ?_⟩
  simpa only [semoStep, choice] using
    (canonicalLOTZ_lower_extension_exact population k hk hcanonical hfresh)

end ECRuntimeMOCO
