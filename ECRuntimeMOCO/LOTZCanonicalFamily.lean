import ECRuntimeMOCO.LOTZCanonicalLeading

/-!
# M2, Stage 492: size and first-coordinate geometry of canonical LOTZ family

The `n + 1` canonical genotypes are pairwise distinct and attain every
LeadingOnes level from zero to n. This is a genotype-level fact (needed for
uniform SEMO parent selection), not a claim that arbitrary populations form a
contiguous LOTZ Pareto interval. The full TrailingZeros coordinate and the
Theta(n^3) waiting-time calculation remain open.
-/

namespace ECRuntimeMOCO

/-- Canonical LOTZ representatives at distinct prefix levels are distinct. -/
theorem canonicalLOTZ_ne_of_ne (n k l : Nat)
    (hk : k ≤ n) (hl : l ≤ n) (hne : k ≠ l) :
    canonicalLOTZ n k ≠ canonicalLOTZ n l := by
  intro heq
  have hfirst := congrArg ECRuntime.leadingOnes heq
  rw [leadingOnes_canonicalLOTZ n k hk,
      leadingOnes_canonicalLOTZ n l hl] at hfirst
  exact hne hfirst

/-- The n+1 indexed canonical genotypes form an injectively parametrized
family of decision points. No objective/genotype identification is assumed. -/
theorem canonicalLOTZ_injective (n : Nat) :
    Function.Injective (fun k : Fin (n + 1) => canonicalLOTZ n k.val) := by
  intro k l h
  have hk : k.val ≤ n := by omega
  have hl : l.val ≤ n := by omega
  have hval : k.val = l.val := by
    calc
      k.val = ECRuntime.leadingOnes (canonicalLOTZ n k.val) :=
        (leadingOnes_canonicalLOTZ n k.val hk).symm
      _ = ECRuntime.leadingOnes (canonicalLOTZ n l.val) :=
        congrArg ECRuntime.leadingOnes h
      _ = l.val := leadingOnes_canonicalLOTZ n l.val hl
  exact Fin.ext hval

/-- If the genotype archive contains all canonical LOTZ representatives,
its objective image has a vector at every first-objective level 0,...,n.
The second objective is intentionally not yet asserted. -/
theorem lotzImage_first_coordinate_covers (n : Nat)
    (population : Finset (ECRuntime.BitString n))
    (hcanonical : ∀ k, k ≤ n → canonicalLOTZ n k ∈ population) :
    ∀ k, k ≤ n → ∃ v, v ∈ lotzImage population ∧ v.1 = k := by
  classical
  intro k hk
  refine ⟨lotz (canonicalLOTZ n k), ?_, ?_⟩
  · exact Finset.mem_image.mpr
      ⟨canonicalLOTZ n k, hcanonical k hk, rfl⟩
  · exact lotz_canonicalLOTZ_first n k hk

end ECRuntimeMOCO
