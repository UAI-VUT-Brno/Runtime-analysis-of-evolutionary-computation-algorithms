import ECRuntimeMOCO.LOTZSourceGuardedRuntimeLower
namespace ECRuntimeMOCOTest
attribute [local instance] Classical.propDecidable
open ECRuntimeMOCO
#check @lotzSourcePostFrontInterval
#check @lotzSourcePostFrontPotential
#check @lotzSourcePostFrontDoneOrInvalid
#check @lotzSourcePostFrontInterval_positive_successor
#check @lotzSourcePostFrontPotential_nonneg
#check @lotzSourcePostFront_full_card
#check @lotzSourcePostFrontPotential_zero_target
#check @lotzSourcePostFrontPotential_row_eq
#check @lotzSourcePostFrontPotential_drift_le_one
#check @lotzSEMO_postFront_runtimeSup_ge_sourcePotential
example (n lo hi : Nat) (hn : 0 < n) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hnotfull : (canonicalLOTZInterval n lo hi).card < n + 1) :
    ENNReal.ofReal
      (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget (canonicalLOTZInterval n lo hi) :=
  lotzSEMO_postFront_runtimeSup_ge_sourcePotential n lo hi hn hlo hhi hnotfull
end ECRuntimeMOCOTest
