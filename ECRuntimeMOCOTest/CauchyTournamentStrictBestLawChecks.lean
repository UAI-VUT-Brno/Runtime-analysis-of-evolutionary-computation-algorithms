import ECRuntimeMOCO.CauchyTournamentStrictBestLaw
namespace ECRuntimeMOCOTest
example (k q : Nat) (hk : 0 < k)
    (fitness : Fin (2 * k) → Real)
    (hvalid : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (a : Fin (2 * k))
    (hbest : ∀ b, b ≠ a → fitness b < fitness a)
    (survivors : Finset (Fin (2 * k))) (hmiss : a ∉ survivors) :
    ECRuntimeMOCO.epTournamentSurvivorPMF k q fitness hvalid survivors = 0 :=
  ECRuntimeMOCO.epTournamentSurvivorPMF_zero_of_missing_strictBest
    k q hk fitness hvalid a hbest survivors hmiss
end ECRuntimeMOCOTest
