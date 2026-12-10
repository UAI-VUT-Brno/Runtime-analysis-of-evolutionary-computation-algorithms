import ECRuntimeMOCO.CauchyTournamentMeasurableTopK
namespace ECRuntimeMOCOTest
example {N : Nat} (draw : Fin N -> Finset (Fin N)) (a : Fin N) :
    Measurable (fun fitness : Fin N -> Real =>
      ECRuntimeMOCO.epTournamentRank fitness draw a) :=
  ECRuntimeMOCO.epTournamentRank_measurable draw a
example (k : Nat) (draw : Fin (2 * k) -> Finset (Fin (2 * k)))
    (a : Fin (2 * k)) :
    MeasurableSet {fitness : Fin (2 * k) -> Real |
      a ∈ ECRuntimeMOCO.epTournamentTopK k fitness draw} :=
  ECRuntimeMOCO.epTournamentTopK_mem_measurableSet k draw a
end ECRuntimeMOCOTest
