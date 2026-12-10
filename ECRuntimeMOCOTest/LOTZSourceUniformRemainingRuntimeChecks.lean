import ECRuntimeMOCO.LOTZSourceUniformRemainingRuntime

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzTwoPhasePotential_uniform_le
#check @lotzSEMO_valid_runtimeSup_le_uniform_cubic

example (n : Nat) (population : Finset (ECRuntime.BitString n)) :
    lotzTwoPhasePotential population ≤ 2 * (n : Real) + 1 :=
  lotzTwoPhasePotential_uniform_le n population

example (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget population ≤
    ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) :=
  lotzSEMO_valid_runtimeSup_le_uniform_cubic n hn population hvalid
end ECRuntimeMOCOTest
