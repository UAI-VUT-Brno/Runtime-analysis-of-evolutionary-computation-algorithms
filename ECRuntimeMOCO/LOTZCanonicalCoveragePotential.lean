import ECRuntimeMOCO.LOTZGlobalParetoRetention

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 577

Track discovered Pareto-optimal canonical LOTZ genotypes by their Fin indices
rather than assuming the actual SEMO population is a contiguous interval.
The resulting missing-canonical-level potential is monotone for *every*
selection transition, including transitions that insert noncanonical points.
Uniform progress of this potential from arbitrary populations is still open.
-/

namespace ECRuntimeMOCO

/-- Exactly the canonical LOTZ indices already represented by genotypes
in the current actual SEMO population. -/
noncomputable def lotzSeenCanonicalIndices {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun k => canonicalLOTZ n k.val ∈ population)

/-- Actual environmental selection cannot remove a previously discovered
canonical LOTZ genotype, whether or not the remaining archive is canonical. -/
theorem lotzSeenCanonicalIndices_select_subset {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    lotzSeenCanonicalIndices population ⊆
      lotzSeenCanonicalIndices (semoSelect lotz population child) := by
  classical
  intro k hk
  change k ∈ Finset.univ.filter
    (fun j : Fin (n + 1) => canonicalLOTZ n j.val ∈ population) at hk
  change k ∈ Finset.univ.filter
    (fun j : Fin (n + 1) =>
      canonicalLOTZ n j.val ∈ semoSelect lotz population child)
  have hkval : k.val ≤ n := by omega
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ k,
      canonicalLOTZ_persistent_under_semo population child k.val hkval
        (Finset.mem_filter.mp hk).2⟩

/-- Number of *canonical genotype levels* still missing. Unlike the old
interval deficit, this potential is defined for arbitrary SEMO populations. -/
noncomputable def lotzMissingCanonicalCount {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Nat :=
  (n + 1) - (lotzSeenCanonicalIndices population).card

/-- The number of missing canonical levels never increases along any
actual SEMO selection step. -/
theorem lotzMissingCanonicalCount_select_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    lotzMissingCanonicalCount (semoSelect lotz population child) ≤
      lotzMissingCanonicalCount population := by
  unfold lotzMissingCanonicalCount
  have hcard := Finset.card_le_card
    (lotzSeenCanonicalIndices_select_subset population child)
  omega

end ECRuntimeMOCO
