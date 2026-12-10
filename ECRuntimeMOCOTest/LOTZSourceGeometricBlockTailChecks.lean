import ECRuntimeMOCO.LOTZSourceGeometricBlockTail

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSEMO_valid_geometricBlock_survival_le
example (n : Nat) (hn : 0 < n) (r : Nat)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
      lotzFullCanonicalTargetᶜ (r * (6 * (n + 1) ^ 3)) population ≤
        ((1 : Real) / 2) ^ r :=
  lotzSEMO_valid_geometricBlock_survival_le n hn r population hvalid
end ECRuntimeMOCOTest
