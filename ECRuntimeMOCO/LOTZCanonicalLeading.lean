import ECRuntimeMOCO.LOTZEndpointPopulation
import ECRuntime.LeadingOnesSymmetry

/-!
# M2: canonical LOTZ search points and their first objective

The eventual LOTZ interval runtime proof requires a faithful genotype-level
parametrization of the Pareto front. Here the prefix coordinate is computed
exactly using certified LeadingOnes lemmas from the original ECRuntime branch.
The trailing-zero coordinate and full interval theorem remain separate goals.
-/

namespace ECRuntimeMOCO

/-- The first `k` bits of the canonical LOTZ genotype are all true. -/
theorem canonicalLOTZ_prefix_true (n k : Nat)
    (i : Fin n) (hi : i.val < k) :
    canonicalLOTZ n k i = true := by
  simp [canonicalLOTZ, hi]

/-- All bits at or after `k` in the canonical LOTZ genotype are false. -/
theorem canonicalLOTZ_suffix_false (n k : Nat)
    (i : Fin n) (hi : k ≤ i.val) :
    canonicalLOTZ n k i = false := by
  simp [canonicalLOTZ, not_lt.mpr hi]

/-- The LeadingOnes coordinate of `1^k 0^(n-k)` equals `k` exactly. -/
theorem leadingOnes_canonicalLOTZ (n k : Nat) (hk : k ≤ n) :
    ECRuntime.leadingOnes (canonicalLOTZ n k) = k := by
  by_cases hkn : k < n
  · let i : Fin n := ⟨k, hkn⟩
    have hp : ∀ j : Fin n, j.val < i.val →
        canonicalLOTZ n k j = true := by
      intro j hj
      exact canonicalLOTZ_prefix_true n k j hj
    have hf : canonicalLOTZ n k i = false :=
      canonicalLOTZ_suffix_false n k i (le_refl k)
    have heq := ECRuntime.leadingOnes_eq_of_prefix_true_bit_false
      (canonicalLOTZ n k) i hp hf
    simpa [i] using heq
  · have hfull : k = n := by omega
    subst k
    simp

/-- Every canonical LOTZ genotype has first objective `k`; this is a
necessary ingredient for proving its complete two-coordinate Pareto vector. -/
theorem lotz_canonicalLOTZ_first (n k : Nat) (hk : k ≤ n) :
    (lotz (canonicalLOTZ n k)).1 = k := by
  exact leadingOnes_canonicalLOTZ n k hk

end ECRuntimeMOCO
