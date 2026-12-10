import ECRuntimeMOCO.CauchyTournamentRankMonotonic
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a b : Fin N)
    (hab : ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a b) :
    ECRuntimeMOCO.epTournamentRank fitness draw a <
      ECRuntimeMOCO.epTournamentRank fitness draw b :=
  ECRuntimeMOCO.epTournamentIndexOutranks_rank_lt fitness draw a b hab
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) :
    Function.Injective (ECRuntimeMOCO.epTournamentRank fitness draw) :=
  ECRuntimeMOCO.epTournamentIndexOutranks_rank_injective fitness draw
end ECRuntimeMOCOTest
