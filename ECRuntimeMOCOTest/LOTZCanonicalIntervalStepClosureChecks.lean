import ECRuntimeMOCO.LOTZCanonicalIntervalStepClosure

/-! Frozen exact theorem-type regressions for Proof 113 M2-B5i. -/
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

example {n k : Nat} (hk : k ≤ n) (i : Fin n)
    (hinterior : i.val + 1 < k ∨ k < i.val) :
    weakDominates (lotz (canonicalLOTZ n k))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) :=
  lotzCanonical_nonboundary_flip_weaklyDominated hk i hinterior

example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (choice : SEMOChoice (canonicalLOTZInterval n lo hi)) :
    semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n lo hi ∨
    (0 < lo ∧
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n (lo - 1) hi) ∨
    (hi < n ∧
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n lo (hi + 1)) :=
  canonicalLOTZInterval_all_choices_closed n lo hi hlo hhi choice

end ECRuntimeMOCOTest
