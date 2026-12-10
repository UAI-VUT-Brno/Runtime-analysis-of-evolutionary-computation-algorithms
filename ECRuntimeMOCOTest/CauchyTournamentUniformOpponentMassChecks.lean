import ECRuntimeMOCO.CauchyTournamentUniformOpponentMass
namespace ECRuntimeMOCOTest
example (k q : Nat) (a : Fin (2 * k))
    (hlegal : (ECRuntimeMOCO.epTournamentLegalOpponentSets k q a).Nonempty) :
    (∑ s ∈ ECRuntimeMOCO.epTournamentLegalOpponentSets k q a,
      ECRuntimeMOCO.epTournamentOpponentUniformWeight k q a s) = 1 :=
  ECRuntimeMOCO.epTournamentOpponentUniformWeight_normalized k q a hlegal
end ECRuntimeMOCOTest
