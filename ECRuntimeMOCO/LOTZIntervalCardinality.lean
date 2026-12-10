import ECRuntimeMOCO.LOTZCanonicalIntervalProgress

/-!
# M2 / E3, Stage 537: exact canonical LOTZ interval cardinality

The accepted boundary-transition theorems measure parent-selection
probability using the population size. This module proves that a canonical
contiguous interval of front genotypes has *exactly* as many members as its
integer-index interval, using Mathlib's `Finset.card_image_of_injOn`.
This supplies a genuine polynomial denominator for the cubic runtime phase;
closure under all one-bit mutations remains open.
-/

namespace ECRuntimeMOCO

/-- Canonical LOTZ encoding is injective on a valid index interval. -/
theorem canonicalLOTZInterval_injOn (n lo hi : Nat) (hhi : hi ≤ n) :
    Set.InjOn (canonicalLOTZ n)
      (↑(Finset.Icc lo hi) : Set Nat) := by
  classical
  intro a ha b hb heq
  have ha' : a ≤ hi := (Finset.mem_Icc.mp ha).2
  have hb' : b ≤ hi := (Finset.mem_Icc.mp hb).2
  by_contra hne
  exact (canonicalLOTZ_ne_of_ne n a b
    (le_trans ha' hhi) (le_trans hb' hhi) hne) heq

/-- The genotype interval and its natural-number index set have equal
cardinality, even when `lo > hi` (both are empty). -/
theorem canonicalLOTZInterval_card_eq_Icc (n lo hi : Nat)
    (hhi : hi ≤ n) :
    (canonicalLOTZInterval n lo hi).card =
      (Finset.Icc lo hi).card := by
  classical
  unfold canonicalLOTZInterval
  exact Finset.card_image_of_injOn
    (s := Finset.Icc lo hi)
    (f := canonicalLOTZ n)
    (canonicalLOTZInterval_injOn n lo hi hhi)

/-- No canonical LOTZ interval contains more than n+1 selectable parents. -/
theorem canonicalLOTZInterval_card_le (n lo hi : Nat)
    (hhi : hi ≤ n) :
    (canonicalLOTZInterval n lo hi).card ≤ n + 1 := by
  rw [canonicalLOTZInterval_card_eq_Icc n lo hi hhi]
  have hsub : Finset.Icc lo hi ⊆ Finset.range (n + 1) := by
    intro k hk
    have hkhi : k ≤ hi := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  simpa using hcard

end ECRuntimeMOCO
