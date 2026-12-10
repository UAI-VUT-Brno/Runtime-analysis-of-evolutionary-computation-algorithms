import ECRuntimeMOCO.CauchyTournamentJointOpponentSupport
namespace ECRuntimeMOCOTest
example (k q : Nat) (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (a : Fin (2 * k))
    (hbad : draw a ∉ ECRuntimeMOCO.epTournamentLegalOpponentSets k q a) :
    ECRuntimeMOCO.epTournamentJointOpponentWeight k q draw = 0 :=
  ECRuntimeMOCO.epTournamentJointOpponentWeight_zero_of_illegal k q draw a hbad
end ECRuntimeMOCOTest
