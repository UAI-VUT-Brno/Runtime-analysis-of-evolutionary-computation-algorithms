import ECRuntimeMOCO.CauchyTournamentSurvivorPushforward
namespace ECRuntimeMOCOTest
example (k q : Nat) (fitness : Fin (2 * k) → Real)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q) :
    (∑ survivors : Finset (Fin (2 * k)),
      ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors) = 1 :=
  ECRuntimeMOCO.epTournamentSurvivorMass_normalized k q fitness hadmissible
end ECRuntimeMOCOTest
