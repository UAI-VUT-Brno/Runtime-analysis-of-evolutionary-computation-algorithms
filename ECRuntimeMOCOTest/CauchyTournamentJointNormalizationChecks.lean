import ECRuntimeMOCO.CauchyTournamentJointNormalization
namespace ECRuntimeMOCOTest
example (k q : Nat) (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q) :
    (∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
      ECRuntimeMOCO.epTournamentJointOpponentWeight k q draw) = 1 :=
  ECRuntimeMOCO.epTournamentJointOpponentWeight_normalized k q hadmissible
end ECRuntimeMOCOTest
