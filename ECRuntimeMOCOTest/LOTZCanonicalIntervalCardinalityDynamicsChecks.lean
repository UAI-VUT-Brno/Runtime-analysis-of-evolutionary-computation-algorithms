import ECRuntimeMOCO.LOTZCanonicalIntervalCardinalityDynamics

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

#check @canonicalLOTZInterval_actual_positive_successor_card

example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hweight : semoTotalTransition lotz
       (canonicalLOTZInterval n lo hi) next ≠ 0) :
    next.card = (canonicalLOTZInterval n lo hi).card ∨
      next.card = (canonicalLOTZInterval n lo hi).card + 1 :=
  canonicalLOTZInterval_actual_positive_successor_card
    n lo hi hlo hhi hn next hweight

end ECRuntimeMOCOTest
