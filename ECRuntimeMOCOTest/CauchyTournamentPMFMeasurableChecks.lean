import ECRuntimeMOCO.CauchyTournamentPMFMeasurable

namespace ECRuntimeMOCOTest
example (k q : Nat)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k))) :
    Measurable (fun fitness : Fin (2 * k) → Real =>
      ECRuntimeMOCO.epTournamentSurvivorPMF k q fitness hadmissible survivors) :=
  ECRuntimeMOCO.epTournamentSurvivorPMF_mass_measurable
    k q hadmissible survivors
end ECRuntimeMOCOTest
