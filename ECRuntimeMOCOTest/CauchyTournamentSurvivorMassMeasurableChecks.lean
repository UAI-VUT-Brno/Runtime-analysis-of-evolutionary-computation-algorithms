import ECRuntimeMOCO.CauchyTournamentSurvivorMassMeasurable

namespace ECRuntimeMOCOTest
example (k : Nat) (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (survivors : Finset (Fin (2 * k))) :
    MeasurableSet {fitness : Fin (2 * k) → Real |
      ECRuntimeMOCO.epTournamentTopK k fitness draw = survivors} := by
  exact ECRuntimeMOCO.epTournamentTopK_eq_measurableSet k draw survivors

example (k q : Nat) (survivors : Finset (Fin (2 * k))) :
    Measurable (fun fitness : Fin (2 * k) → Real =>
      ECRuntimeMOCO.epTournamentSurvivorMass k q fitness survivors) := by
  exact ECRuntimeMOCO.epTournamentSurvivorMass_measurable k q survivors
end ECRuntimeMOCOTest
