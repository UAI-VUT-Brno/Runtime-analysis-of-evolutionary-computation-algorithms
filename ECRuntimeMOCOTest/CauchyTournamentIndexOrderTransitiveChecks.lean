import ECRuntimeMOCO.CauchyTournamentIndexOrderTransitive
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a : Fin N) :
    ¬ ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a a :=
  ECRuntimeMOCO.epTournamentIndexOutranks_irrefl fitness draw a
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a b c : Fin N)
    (hab : ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a b)
    (hbc : ECRuntimeMOCO.epTournamentIndexOutranks fitness draw b c) :
    ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a c :=
  ECRuntimeMOCO.epTournamentIndexOutranks_trans fitness draw a b c hab hbc
end ECRuntimeMOCOTest
