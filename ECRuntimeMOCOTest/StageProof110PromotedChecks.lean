import ECRuntimeMOCO.StageProof110Promoted
import ECRuntimeMOCOTest.StageProof109PromotedChecks
import ECRuntimeMOCOTest.LOTZSEMOAntichainPreservationChecks
import ECRuntimeMOCOTest.CauchyTournamentMeasurableTopKChecks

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

example (k : Nat) (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (a : Fin (2 * k)) :
    MeasurableSet {fitness : Fin (2 * k) → Real |
      a ∈ ECRuntimeMOCO.epTournamentTopK k fitness draw} :=
  ECRuntimeMOCO.epTournamentTopK_mem_measurableSet k draw a
end ECRuntimeMOCOTest
