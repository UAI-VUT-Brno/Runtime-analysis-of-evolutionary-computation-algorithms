import ECRuntimeMOCO.LOTZSourceTwoPhaseGlobalRuntimeLower
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
attribute [local instance] Classical.propDecidable
#check @lotzSourceTwoPhasePotential_zero_target
#check @lotzSourceTwoPhasePotential_postFront_row_eq
#check @lotzSourceTwoPhasePotential_drift_le_one
#check @lotzSourceTwoPhasePotential_global_drift
#check @lotzSEMO_arbitrarySingleton_runtimeSup_ge_cubic
example (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) :=
  lotzSEMO_arbitrarySingleton_runtimeSup_ge_cubic n parent hn
end ECRuntimeMOCOTest
