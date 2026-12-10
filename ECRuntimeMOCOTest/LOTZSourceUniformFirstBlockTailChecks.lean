import ECRuntimeMOCO.LOTZSourceUniformFirstBlockTail

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSEMO_valid_firstBlock_survival_le_half
example (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
      lotzFullCanonicalTargetᶜ (6 * (n + 1) ^ 3) population ≤
        (1 : Real) / 2 :=
  lotzSEMO_valid_firstBlock_survival_le_half n hn population hvalid
end ECRuntimeMOCOTest
