import ECRuntimeMOCO.LOTZCanonicalFrontCoverage

/-!
# M2, Stage 502: actual one-bit edges of the canonical LOTZ front

In the `1^k 0^(n-k)` family, flipping the first zero (or the last one)
gives exactly the next (or previous) canonical genotype, not merely a
vector with a neighboring LeadingOnes score. These equalities connect
the complete Pareto front to the real genotype-level SEMO mutation law.
-/

namespace ECRuntimeMOCO

/-- A one-bit mutation at coordinate `k` moves the canonical LOTZ genotype
from front index `k` to `k+1`, for `k<n`. -/
theorem canonicalLOTZ_flip_upper (n k : Nat) (hk : k < n) :
    oneBitOffspring (canonicalLOTZ n k) ⟨k, hk⟩ =
      canonicalLOTZ n (k + 1) := by
  funext i
  by_cases hi : i = (⟨k, hk⟩ : Fin n)
  · subst i
    simp [oneBitOffspring, ECRuntime.mutateWithMask, canonicalLOTZ]
  · have hne : i.val ≠ k := by
      intro heq
      exact hi (Fin.ext heq)
    have hiff : i.val < k ↔ i.val < k + 1 := by omega
    simp [oneBitOffspring, ECRuntime.mutateWithMask,
      canonicalLOTZ, hi, hiff]

/-- A legal SEMO parent and the designated first-zero coordinate has a
canonical successor offspring, before selection. -/
theorem canonicalLOTZ_legal_upper_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hk : k < n)
    (hmem : canonicalLOTZ n k ∈ population) :
    ∃ choice : SEMOChoice population,
      oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n (k + 1) := by
  let choice : SEMOChoice population := ⟨canonicalLOTZ n k, hmem, ⟨k, hk⟩⟩
  refine ⟨choice, ?_⟩
  exact canonicalLOTZ_flip_upper n k hk

end ECRuntimeMOCO
