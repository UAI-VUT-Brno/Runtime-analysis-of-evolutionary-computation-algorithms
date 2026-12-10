import ECRuntimeMOCO.LOTZCanonicalFamily

/-!
# M2 extension: exact canonical LOTZ Pareto vectors

The reverse-and-complement symmetry for `1^k 0^(n-k)` identifies its second
objective with the LeadingOnes count of the mirrored canonical genotype.
This is the missing deterministic front identity before the runtime-specific
SEMO interval and parent-selection analysis.
-/

namespace ECRuntimeMOCO

/-- The reverse complement of a canonical prefix of length `k` is the
canonical prefix of length `n-k` (provided `k ≤ n`). -/
theorem reversedComplement_canonicalLOTZ (n k : Nat) (hk : k ≤ n) :
    reversedComplement (canonicalLOTZ n k) =
      canonicalLOTZ n (n - k) := by
  funext i
  have hrev : i.val + i.rev.val + 1 = n := by
    change i.val + (n - (i.val + 1)) + 1 = n
    omega
  by_cases hi : i.rev.val < k
  · have hno : ¬ i.val < n - k := by omega
    simp [reversedComplement, canonicalLOTZ, hno]; omega
  · have hyes : i.val < n - k := by omega
    simp [reversedComplement, canonicalLOTZ, hyes]; omega

/-- The second objective of a canonical LOTZ genotype equals its trailing
zero-suffix length exactly. -/
theorem trailingZeros_canonicalLOTZ (n k : Nat) (hk : k ≤ n) :
    trailingZeros (canonicalLOTZ n k) = n - k := by
  unfold trailingZeros
  rw [reversedComplement_canonicalLOTZ n k hk]
  exact leadingOnes_canonicalLOTZ n (n - k) (Nat.sub_le n k)

/-- Every canonical genotype attains its precise LOTZ Pareto vector. -/
theorem lotz_canonicalLOTZ (n k : Nat) (hk : k ≤ n) :
    lotz (canonicalLOTZ n k) = (k, n - k) := by
  apply Prod.ext
  · exact lotz_canonicalLOTZ_first n k hk
  · exact trailingZeros_canonicalLOTZ n k hk

end ECRuntimeMOCO
