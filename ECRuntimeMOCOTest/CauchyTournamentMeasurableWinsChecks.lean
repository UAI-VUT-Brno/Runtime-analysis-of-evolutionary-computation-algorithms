import ECRuntimeMOCO.CauchyTournamentMeasurableWins
namespace ECRuntimeMOCOTest
example {N : Nat} (opponents : Finset (Fin N)) (a : Fin N) :
    Measurable (fun fitness : Fin N → Real =>
      ECRuntimeMOCO.epTournamentWinCount fitness opponents a) :=
  ECRuntimeMOCO.epTournamentWinCount_measurable opponents a
end ECRuntimeMOCOTest
