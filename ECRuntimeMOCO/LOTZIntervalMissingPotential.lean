import ECRuntimeMOCO.LOTZIntervalTransitionMass

/-!
# M2 / Stage 552: exact decrease of missing canonical LOTZ values

On the canonical-interval subclass the number of uncovered Pareto
vectors is n+1 minus the interval cardinality.  Every accepted endpoint
extension decreases this number by exactly one.  Together with the
existing 1/(n(n+1)) transition lower bound, this is the local drift
certificate for the post-first-optimum phase.  Closure of arbitrary
one-bit outcomes within the interval subclass remains open.
-/

namespace ECRuntimeMOCO

/-- Number of canonical Pareto values missing from a valid interval. -/
noncomputable def lotzIntervalMissing (n lo hi : Nat) : Nat :=
  (n + 1) - (canonicalLOTZInterval n lo hi).card

/-- A right-endpoint insertion makes precisely one new Pareto value. -/
theorem canonicalLOTZInterval_upper_card_step (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    (canonicalLOTZInterval n lo (hi + 1)).card =
      (canonicalLOTZInterval n lo hi).card + 1 := by
  classical
  rw [← canonicalLOTZInterval_upper_insert_eq n lo hi hlo]
  exact Finset.card_insert_of_notMem
    (canonicalLOTZInterval_upper_fresh n lo hi hhi)

/-- The missing-front potential decreases by one at an upper extension. -/
theorem lotzIntervalMissing_upper_step (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    lotzIntervalMissing n lo (hi + 1) + 1 =
      lotzIntervalMissing n lo hi := by
  have hcard := canonicalLOTZInterval_upper_card_step n lo hi hlo hhi
  have hupper := canonicalLOTZInterval_card_le n lo (hi + 1) (by omega)
  unfold lotzIntervalMissing
  omega

/-- A left-endpoint insertion also makes precisely one new Pareto value. -/
theorem canonicalLOTZInterval_lower_card_step (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    (canonicalLOTZInterval n (lo - 1) hi).card =
      (canonicalLOTZInterval n lo hi).card + 1 := by
  classical
  rw [← canonicalLOTZInterval_lower_insert_eq n lo hi hlo hbound]
  exact Finset.card_insert_of_notMem
    (canonicalLOTZInterval_lower_fresh n lo hi hlo hhi)

/-- The missing-front potential decreases by one at a lower extension. -/
theorem lotzIntervalMissing_lower_step (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    lotzIntervalMissing n (lo - 1) hi + 1 =
      lotzIntervalMissing n lo hi := by
  have hcard := canonicalLOTZInterval_lower_card_step n lo hi hlo hbound hhi
  have hupper := canonicalLOTZInterval_card_le n (lo - 1) hi hhi
  unfold lotzIntervalMissing
  omega

end ECRuntimeMOCO
