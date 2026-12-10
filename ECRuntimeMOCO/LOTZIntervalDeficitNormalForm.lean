import ECRuntimeMOCO.LOTZIncompleteBoundaryProgress

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 562: exact interval deficit

The missing LOTZ front is the number of canonical points left of the
interval plus the number right of it. This identifies the true stopping
condition of the canonical-interval process without asserting that the
full SEMO chain is confined to canonical intervals.
-/

namespace ECRuntimeMOCO

/-- A well-formed canonical LOTZ interval has an explicit missing-front
potential: its unrepresented left prefix plus its unrepresented suffix. -/
theorem lotzIntervalMissing_eq_left_add_right (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    lotzIntervalMissing n lo hi = lo + (n - hi) := by
  have hcard : (canonicalLOTZInterval n lo hi).card = hi + 1 - lo := by
    rw [canonicalLOTZInterval_card_eq_Icc n lo hi hhi]
    simp
  unfold lotzIntervalMissing
  omega

/-- The interval has discovered every canonical Pareto value exactly
when it spans all indices from zero to n. -/
theorem lotzIntervalMissing_eq_zero_iff_full (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    lotzIntervalMissing n lo hi = 0 ↔ lo = 0 ∧ hi = n := by
  rw [lotzIntervalMissing_eq_left_add_right n lo hi hlo hhi]
  omega

end ECRuntimeMOCO
