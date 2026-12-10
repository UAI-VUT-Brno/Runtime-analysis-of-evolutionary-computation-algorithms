import ECRuntimeMOCO.CauchyTournamentBestRetention
namespace ECRuntimeMOCOTest
example (k q : Nat) (hk : 0 < k)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (hlegal : ∀ b, draw b ∈ ECRuntimeMOCO.epTournamentLegalOpponentSets k q b)
    (a : Fin (2 * k))
    (hbest : ∀ b, b ≠ a → fitness b < fitness a) :
    a ∈ ECRuntimeMOCO.epTournamentTopK k fitness draw :=
  ECRuntimeMOCO.epTournamentTopK_contains_strictBest k q hk fitness draw hlegal a hbest
end ECRuntimeMOCOTest
