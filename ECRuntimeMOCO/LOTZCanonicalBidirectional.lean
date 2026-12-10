import ECRuntimeMOCO.LOTZCanonicalMutationAccess

/-!
# M2, Stage 507: bidirectional edges of the exact LOTZ Pareto path

Both endpoints of each canonical edge are linked by the genuine one-bit
mutation operator. The resulting offspring has the precise LOTZ objective
vector. These statements do not yet assert that an arbitrary SEMO
population is a contiguous Pareto interval or assign a runtime to it.
-/

namespace ECRuntimeMOCO

/-- Flipping the final one of a canonical LOTZ genotype moves one step
backward along the Pareto front. -/
theorem canonicalLOTZ_flip_lower (n k : Nat) (hk : k < n) :
    oneBitOffspring (canonicalLOTZ n (k + 1)) ⟨k, hk⟩ =
      canonicalLOTZ n k := by
  funext i
  by_cases hi : i = (⟨k, hk⟩ : Fin n)
  · subst i
    simp [oneBitOffspring, ECRuntime.mutateWithMask, canonicalLOTZ]
  · have hne : i.val ≠ k := by
      intro heq
      exact hi (Fin.ext heq)
    have hiff : i.val < k + 1 ↔ i.val < k := by omega
    simp [oneBitOffspring, ECRuntime.mutateWithMask,
      canonicalLOTZ, hi, hiff]

/-- An already stored canonical genotype at index `k+1` admits a legal
SEMO parent/coordinate choice whose offspring is the preceding front point. -/
theorem canonicalLOTZ_legal_lower_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hk : k < n)
    (hmem : canonicalLOTZ n (k + 1) ∈ population) :
    ∃ choice : SEMOChoice population,
      oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n k := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n (k + 1), hmem, ⟨k, hk⟩⟩
  exact ⟨choice, canonicalLOTZ_flip_lower n k hk⟩

/-- The upward transition attains the exact next Pareto objective vector. -/
theorem canonicalLOTZ_flip_upper_objectives (n k : Nat) (hk : k < n) :
    lotz (oneBitOffspring (canonicalLOTZ n k) ⟨k, hk⟩) =
      (k + 1, n - (k + 1)) := by
  rw [canonicalLOTZ_flip_upper n k hk]
  exact lotz_canonicalLOTZ n (k + 1) (Nat.succ_le_of_lt hk)

/-- The downward transition attains the exact preceding Pareto vector. -/
theorem canonicalLOTZ_flip_lower_objectives (n k : Nat) (hk : k < n) :
    lotz (oneBitOffspring (canonicalLOTZ n (k + 1)) ⟨k, hk⟩) =
      (k, n - k) := by
  rw [canonicalLOTZ_flip_lower n k hk]
  exact lotz_canonicalLOTZ n k (Nat.le_of_lt hk)

end ECRuntimeMOCO
