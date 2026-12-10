import ECRuntimeMOCO.LOTZSourceArbitraryCubicSandwich

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzTwoPhasePotential_singleton_le
#check @lotzSEMO_arbitrarySingleton_runtimeSup_le_cubic
#check @lotzSEMO_arbitrarySingleton_runtimeSup_cubic_sandwich

example (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) ∧
    ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) ≤
      ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) :=
  lotzSEMO_arbitrarySingleton_runtimeSup_cubic_sandwich n parent hn
end ECRuntimeMOCOTest
