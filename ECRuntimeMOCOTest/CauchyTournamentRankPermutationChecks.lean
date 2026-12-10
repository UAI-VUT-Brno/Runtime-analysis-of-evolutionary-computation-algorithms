import ECRuntimeMOCO.CauchyTournamentRankPermutation
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) :
    Function.Bijective (fun a : Fin N =>
      (⟨ECRuntimeMOCO.epTournamentRank fitness draw a,
        ECRuntimeMOCO.epTournamentRank_lt_card fitness draw a⟩ : Fin N)) :=
  ECRuntimeMOCO.epTournamentRank_fin_bijective fitness draw
end ECRuntimeMOCOTest
