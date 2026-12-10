import ECRuntimeMOCO.LOTZCanonicalIntervalKernelClosed

namespace ECRuntimeMOCOTest

example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi) next ≠ 0) :
    next = ECRuntimeMOCO.canonicalLOTZInterval n lo hi ∨
    (0 < lo ∧ next = ECRuntimeMOCO.canonicalLOTZInterval n (lo - 1) hi) ∨
    (hi < n ∧ next = ECRuntimeMOCO.canonicalLOTZInterval n lo (hi + 1)) :=
  ECRuntimeMOCO.canonicalLOTZInterval_actual_positive_successor_closed
    n lo hi hlo hhi hn next hweight

example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hbad : ¬ (next = ECRuntimeMOCO.canonicalLOTZInterval n lo hi ∨
      (0 < lo ∧ next = ECRuntimeMOCO.canonicalLOTZInterval n (lo - 1) hi) ∨
      (hi < n ∧ next = ECRuntimeMOCO.canonicalLOTZInterval n lo (hi + 1)))) :
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi) next = 0 :=
  ECRuntimeMOCO.canonicalLOTZInterval_bad_successor_mass_zero
    n lo hi hlo hhi hn next hbad

end ECRuntimeMOCOTest
