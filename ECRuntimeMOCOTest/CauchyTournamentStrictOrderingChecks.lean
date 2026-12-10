import ECRuntimeMOCO.CauchyTournamentStrictOrdering
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a : Fin N) :
    ¬ ECRuntimeMOCO.epTournamentOutranks fitness opponents a a :=
  ECRuntimeMOCO.epTournamentOutranks_irrefl fitness opponents a
example {N : Nat} (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a b c : Fin N)
    (hab : ECRuntimeMOCO.epTournamentOutranks fitness opponents a b)
    (hbc : ECRuntimeMOCO.epTournamentOutranks fitness opponents b c) :
    ECRuntimeMOCO.epTournamentOutranks fitness opponents a c :=
  ECRuntimeMOCO.epTournamentOutranks_trans fitness opponents a b c hab hbc
end ECRuntimeMOCOTest
