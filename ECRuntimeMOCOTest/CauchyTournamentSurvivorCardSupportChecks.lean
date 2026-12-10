import ECRuntimeMOCO.CauchyTournamentSurvivorCardSupport

/-! Frozen randomized opponent-survivor support, not source tie equivalence. -/
namespace ECRuntimeMOCOTest

example (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k)))
    (hcard : survivors.card ≠ k) :
    ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors = 0 :=
  ECRuntimeMOCO.epTournamentSurvivorMass_zero_of_card_ne
    k q fitness survivors hcard

end ECRuntimeMOCOTest
