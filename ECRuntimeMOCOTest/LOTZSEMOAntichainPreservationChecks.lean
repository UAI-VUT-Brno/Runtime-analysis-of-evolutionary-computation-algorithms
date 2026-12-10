import ECRuntimeMOCO.LOTZSEMOAntichainPreservation

namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hanti : ECRuntimeMOCO.IsArchiveAntichain
      (ECRuntimeMOCO.populationImage ECRuntimeMOCO.lotz population)) :
    ECRuntimeMOCO.IsArchiveAntichain
      (ECRuntimeMOCO.populationImage ECRuntimeMOCO.lotz
        (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.lotz population child)) :=
  ECRuntimeMOCO.lotzSEMO_select_preserves_objectiveAntichain
    population child hanti
end ECRuntimeMOCOTest
