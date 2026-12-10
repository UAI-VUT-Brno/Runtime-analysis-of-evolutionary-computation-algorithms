import ECRuntimeMOCO.LOTZCanonicalProposalNeighbors
import ECRuntimeMOCO.LOTZOneBitReverseComplement
import ECRuntimeMOCO.LOTZCanonicalReverse

/-!
# M2-B5d — genuine reverse-neighbor objective geometry

Pass A. Every parent that can propose a missing canonical LOTZ point
`1^k 0^(n-k)` is its unique reverse one-bit neighbor (certified B5a).
The neighbors left of the cut have leading-ones value equal to the flipped
coordinate; away from the cut they keep the target's trailing-zero value.
Dually, neighbors on the right have trailing-zero value equal to the
reversed flipped coordinate and, away from the cut, keep leading-ones k.
This divides all genuine reverse proposals into two objective chains,
plus their boundary extrema. It is the key geometric fact needed to
replace the weak n-neighbor bound by at most two coexisting parents in a
Pareto-antichain archive. We do NOT assume the archive consists of
canonical representatives; the full two-chain occupancy theorem and
its preservation under source SEMO remain open.

Pass B. Reuse certified one-bit LeadingOnes lemmas, reverse-complement
conjugacy, and exact canonical objective values. No new axioms or model
simplification. Pending paper-local HPC compilation/type/axiom checks.
-/

namespace ECRuntimeMOCO

/-- Any flip inside the canonical leading-one prefix produces a parent
whose LeadingOnes value is exactly the flipped coordinate. -/
theorem lotzCanonical_reverse_left_leading {n k : Nat} (hk : k ≤ n)
    (i : Fin n) (hi : i.val < k) :
    (lotz (oneBitOffspring (canonicalLOTZ n k) i)).1 = i.val := by
  apply lotz_oneBit_leading_eq_of_inside_prefix
  rw [leadingOnes_canonicalLOTZ n k hk]
  exact hi

/-- A flip strictly before the final leading one leaves the canonical
trailing-zero suffix unchanged. The final-one boundary is deliberately
excluded: it creates the canonical predecessor with a longer suffix. -/
theorem lotzCanonical_reverse_left_interior_trailing {n k : Nat}
    (hk : k ≤ n) (i : Fin n) (hi : i.val + 1 < k) :
    (lotz (oneBitOffspring (canonicalLOTZ n k) i)).2 = n - k := by
  have hrev : i.val + i.rev.val + 1 = n := by
    change i.val + (n - (i.val + 1)) + 1 = n
    omega
  have hbefore : trailingZeros (canonicalLOTZ n k) < i.rev.val := by
    rw [trailingZeros_canonicalLOTZ n k hk]
    omega
  rw [lotz_oneBit_trailing_eq_of_before_suffix _ i hbefore]
  exact trailingZeros_canonicalLOTZ n k hk

/-- Flipping a zero at or after the first canonical zero yields the exact
reversed trailing-zero count. -/
theorem lotzCanonical_reverse_right_trailing {n k : Nat} (hk : k ≤ n)
    (i : Fin n) (hi : k ≤ i.val) :
    (lotz (oneBitOffspring (canonicalLOTZ n k) i)).2 = i.rev.val := by
  have hrev : i.val + i.rev.val + 1 = n := by
    change i.val + (n - (i.val + 1)) + 1 = n
    omega
  have hinside : i.rev.val < trailingZeros (canonicalLOTZ n k) := by
    rw [trailingZeros_canonicalLOTZ n k hk]
    omega
  exact lotz_oneBit_trailing_eq_of_inside_suffix _ i hinside

/-- Away from the first-zero boundary, a flip inside the canonical zero
suffix keeps the LeadingOnes value k. -/
theorem lotzCanonical_reverse_right_interior_leading {n k : Nat}
    (hk : k ≤ n) (i : Fin n) (hi : k < i.val) :
    (lotz (oneBitOffspring (canonicalLOTZ n k) i)).1 = k := by
  have hlate : ECRuntime.leadingOnes (canonicalLOTZ n k) < i.val := by
    rw [leadingOnes_canonicalLOTZ n k hk]
    exact hi
  rw [lotz_oneBit_leading_eq_of_after_firstZero _ i hlate]
  exact leadingOnes_canonicalLOTZ n k hk

end ECRuntimeMOCO
