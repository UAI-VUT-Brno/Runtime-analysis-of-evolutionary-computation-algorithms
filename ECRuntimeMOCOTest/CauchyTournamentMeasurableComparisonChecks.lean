import ECRuntimeMOCO.CauchyTournamentMeasurableComparison
namespace ECRuntimeMOCOTest
example {N : Nat} (draw : Fin N → Finset (Fin N)) (a b : Fin N) :
    MeasurableSet {fitness : Fin N → Real |
      ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a b} :=
  ECRuntimeMOCO.epTournamentIndexOutranks_measurableSet draw a b
end ECRuntimeMOCOTest
