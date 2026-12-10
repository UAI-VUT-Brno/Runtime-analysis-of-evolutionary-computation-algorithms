import ECRuntimeMOCO.LOTZCanonicalProposalNeighbors

/-!
# M2-B5b — exact per-coordinate occupancy of genuine canonical proposals

Mathematical pass A. An arbitrary resident x can propose a specified
canonical LOTZ genotype by flipping coordinate i only when x is the unique
reverse-flipped neighbor at i. Hence among *all* stored genotypes, at most
one parent per mutation coordinate can propose that canonical genotype.
This explicitly includes noncanonical residents, and uses the genuine
SEMO one-bit mutation operator. Summing over the n coordinates gives at
most n parent/coordinate proposals in any archive.

This is a bound on proposal GEOMETRY, not yet the required cubic full-front
runtime lower bound: the latter needs substantially sharper bounds on
reachable-archive occupancy or a distinct occupation-time argument.

Pass B. Reuse certified M2-B5a and Mathlib's `Finset.card_le_card` and
`Finset.sum_le_sum`. No new axiom and no canonical-population assumption.
Candidate pending owner HPC.
-/

namespace ECRuntimeMOCO

/-- At any fixed coordinate, at most one resident of any genotype archive
can mutate into a specified canonical LOTZ front genotype. -/
theorem lotzCanonical_proposal_parent_filter_card_le_one (n k : Nat)
    (population : Finset (ECRuntime.BitString n)) (i : Fin n) :
    (population.filter (fun x =>
      oneBitOffspring x i = canonicalLOTZ n k)).card ≤ 1 := by
  classical
  have hsubset :
      population.filter (fun x => oneBitOffspring x i = canonicalLOTZ n k) ⊆
        {oneBitOffspring (canonicalLOTZ n k) i} := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have heq := (lotzCanonical_proposal_parent_iff n k x i).mp hx'
    simpa only [Finset.mem_singleton] using heq
  exact (Finset.card_le_card hsubset).trans (by simp)

/-- At most n coordinate/parent pairs can propose a specified canonical
LOTZ point, even if the archive contains arbitrary noncanonical genotypes. -/
theorem lotzCanonical_total_proposal_pairs_le_dim (n k : Nat)
    (population : Finset (ECRuntime.BitString n)) :
    (∑ i : Fin n, (population.filter (fun x =>
      oneBitOffspring x i = canonicalLOTZ n k)).card) ≤ n := by
  classical
  calc
    (∑ i : Fin n, (population.filter (fun x =>
        oneBitOffspring x i = canonicalLOTZ n k)).card) ≤
        ∑ _i : Fin n, 1 := by
          apply Finset.sum_le_sum
          intro i _
          exact lotzCanonical_proposal_parent_filter_card_le_one n k population i
    _ = n := by simp

end ECRuntimeMOCO
