import ECRuntimeMOCO.CauchyTournamentCompleteTieOrder
namespace ECRuntimeMOCOTest
example {N : Nat} (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a b : Fin N) (hne : a ≠ b) :
    ECRuntimeMOCO.epTournamentIndexOutranks fitness draw a b ∨
      ECRuntimeMOCO.epTournamentIndexOutranks fitness draw b a :=
  ECRuntimeMOCO.epTournamentIndexOutranks_total fitness draw a b hne
end ECRuntimeMOCOTest
