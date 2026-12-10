import ECRuntimeMOCO.LOTZCanonicalReverse

/-!
# M2, Stage 497: an explicit complete LOTZ canonical population

The proved reverse-complement identity gives every exact Pareto vector
`(k,n-k)`.  Taking the image of the finite `Fin (n+1)` index set produces
a concrete genotype archive whose objective image contains all n+1
canonical front vectors.  This is a nonvacuous mathematical witness, not
a runtime statement about SEMO finding that population.
-/

namespace ECRuntimeMOCO

/-- All canonical prefix/suffix bitstrings indexed by `k = 0,...,n`. -/
noncomputable def canonicalLOTZPopulation (n : Nat) :
    Finset (ECRuntime.BitString n) := by
  classical
  exact (Finset.univ : Finset (Fin (n + 1))).image
    (fun k => canonicalLOTZ n k.val)

/-- The genotype indexed by `k` belongs to the canonical population. -/
theorem canonicalLOTZ_mem_population (n k : Nat) (hk : k ≤ n) :
    canonicalLOTZ n k ∈ canonicalLOTZPopulation n := by
  classical
  unfold canonicalLOTZPopulation
  apply Finset.mem_image.mpr
  exact ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩

/-- A concrete finite genotype archive realizes every canonical LOTZ
Pareto objective vector.  The claim concerns its image, not the stochastic
probability that SEMO ever reaches it. -/
theorem canonicalLOTZPopulation_full_front (n : Nat) :
    lotzFullFront (n := n) (lotzImage (canonicalLOTZPopulation n)) := by
  classical
  intro k hk
  change (k, n - k) ∈
    (canonicalLOTZPopulation n).image (fun x => lotz x)
  apply Finset.mem_image.mpr
  exact ⟨canonicalLOTZ n k, canonicalLOTZ_mem_population n k hk,
    lotz_canonicalLOTZ n k hk⟩

end ECRuntimeMOCO
