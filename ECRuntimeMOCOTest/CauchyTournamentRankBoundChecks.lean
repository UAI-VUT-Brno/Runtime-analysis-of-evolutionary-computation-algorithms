import ECRuntimeMOCO.CauchyTournamentRankBound
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a : Fin N) :
    ECRuntimeMOCO.epTournamentRank fitness draw a < N :=
  ECRuntimeMOCO.epTournamentRank_lt_card fitness draw a
end ECRuntimeMOCOTest
