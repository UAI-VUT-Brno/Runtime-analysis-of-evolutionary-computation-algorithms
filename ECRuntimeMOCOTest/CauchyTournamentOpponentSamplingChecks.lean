import ECRuntimeMOCO.CauchyTournamentOpponentSampling
namespace ECRuntimeMOCOTest
example (k q : Nat) (a : Fin (2 * k))
    (s : Finset (Fin (2 * k)))
    (hs : s ∈ ECRuntimeMOCO.epTournamentLegalOpponentSets k q a) :
    s.card = q ∧ a ∉ s :=
  ECRuntimeMOCO.epTournamentLegalOpponentSets_card_and_no_self k q a s hs
end ECRuntimeMOCOTest
