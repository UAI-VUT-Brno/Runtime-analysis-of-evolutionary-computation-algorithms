import ECRuntimeMOCO.CauchyTournamentTopKExactCard
namespace ECRuntimeMOCOTest
example (k : Nat) (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (ECRuntimeMOCO.epTournamentTopK k fitness draw).card = k :=
  ECRuntimeMOCO.epTournamentTopK_card_eq k fitness draw
end ECRuntimeMOCOTest
