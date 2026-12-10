import ECRuntimeMOCO.CauchyTournamentSurvivorKernel

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest

example (k q : Nat)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q) :
    IsMarkovKernel (ECRuntimeMOCO.epTournamentSurvivorKernel k q hadmissible) :=
  inferInstance

example (k q : Nat)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k))) :
    ECRuntimeMOCO.epTournamentSurvivorKernel k q hadmissible fitness {survivors} =
      ENNReal.ofReal (ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors) :=
  ECRuntimeMOCO.epTournamentSurvivorKernel_singleton k q hadmissible fitness survivors
end ECRuntimeMOCOTest
