import ECRuntimeMOCO.CauchyTournamentFullOpponentMass
namespace ECRuntimeMOCOTest
example (k q : Nat) (a : Fin (2 * k))
    (hlegal : (ECRuntimeMOCO.epTournamentLegalOpponentSets k q a).Nonempty) :
    (∑ s : Finset (Fin (2 * k)),
      ECRuntimeMOCO.epTournamentOpponentUniformWeight k q a s) = 1 :=
  ECRuntimeMOCO.epTournamentOpponentUniformWeight_sum_univ k q a hlegal
end ECRuntimeMOCOTest
