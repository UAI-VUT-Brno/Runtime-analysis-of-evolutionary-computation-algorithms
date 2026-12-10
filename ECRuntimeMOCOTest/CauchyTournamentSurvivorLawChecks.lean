import ECRuntimeMOCO.CauchyTournamentSurvivorLaw
namespace ECRuntimeMOCOTest
example (k q : Nat) (fitness : Fin (2 * k) → Real)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k))) :
    ECRuntimeMOCO.epTournamentSurvivorPMF k q fitness hadmissible survivors =
      ENNReal.ofReal
        (ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors) :=
  ECRuntimeMOCO.epTournamentSurvivorPMF_apply k q fitness hadmissible survivors

example (k q : Nat) (fitness : Fin (2 * k) → Real)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k)))
    (hcard : survivors.card ≠ k) :
    ECRuntimeMOCO.epTournamentSurvivorPMF k q fitness hadmissible survivors = 0 :=
  ECRuntimeMOCO.epTournamentSurvivorPMF_card_support
    k q fitness hadmissible survivors hcard
end ECRuntimeMOCOTest
