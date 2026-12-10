import ECRuntimeMOCO.LOTZCanonicalIntervalExpansionHazard

namespace ECRuntimeMOCOTest

example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < n) :
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi)
      (ECRuntimeMOCO.canonicalLOTZInterval n lo (hi + 1)) ≤
    2 / (((ECRuntimeMOCO.canonicalLOTZInterval n lo hi).card : Real) *
      (n : Real)) :=
  ECRuntimeMOCO.canonicalLOTZInterval_upper_extension_mass_le_two_div
    n lo hi hlo hhi

example (n lo hi : Nat) (hlo : 0 < lo) (hbound : lo ≤ hi)
    (hhi : hi ≤ n) :
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi)
      (ECRuntimeMOCO.canonicalLOTZInterval n (lo - 1) hi) ≤
    2 / (((ECRuntimeMOCO.canonicalLOTZInterval n lo hi).card : Real) *
      (n : Real)) :=
  ECRuntimeMOCO.canonicalLOTZInterval_lower_extension_mass_le_two_div
    n lo hi hlo hbound hhi

example (n lo hi : Nat) (hlo : 0 < lo) (hbound : lo ≤ hi)
    (hhi : hi < n) :
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi)
      (ECRuntimeMOCO.canonicalLOTZInterval n (lo - 1) hi) +
    ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      (ECRuntimeMOCO.canonicalLOTZInterval n lo hi)
      (ECRuntimeMOCO.canonicalLOTZInterval n lo (hi + 1)) ≤
    4 / (((ECRuntimeMOCO.canonicalLOTZInterval n lo hi).card : Real) *
      (n : Real)) :=
  ECRuntimeMOCO.canonicalLOTZInterval_two_sided_expansion_mass_le_four_div
    n lo hi hlo hbound hhi

end ECRuntimeMOCOTest
