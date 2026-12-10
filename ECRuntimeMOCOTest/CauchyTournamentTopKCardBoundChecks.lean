import ECRuntimeMOCO.CauchyTournamentTopKCardBound
namespace ECRuntimeMOCOTest
example (k : Nat)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (ECRuntimeMOCO.epTournamentTopK k fitness draw).card ≤ k :=
  ECRuntimeMOCO.epTournamentTopK_card_le k fitness draw
end ECRuntimeMOCOTest
