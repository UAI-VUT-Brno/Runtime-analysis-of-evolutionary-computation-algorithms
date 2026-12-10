import ECRuntimeMOCO.CauchyTournamentSurvivorNonnegative
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example (k q : Nat) (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k))) :
    0 ≤ ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors :=
  ECRuntimeMOCO.epTournamentSurvivorMass_nonneg k q fitness survivors
end ECRuntimeMOCOTest
