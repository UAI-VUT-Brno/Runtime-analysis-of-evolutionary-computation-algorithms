import ECRuntimeMOCO.CauchyTournamentFitnessOrderInvariant

namespace ECRuntimeMOCOTest

example {N : Nat} (fitness : Fin N → Real)
    (opponents : Finset (Fin N)) (a : Fin N)
    (g : Real → Real) (hg : StrictMono g) :
    ECRuntimeMOCO.epTournamentWinCount (g ∘ fitness) opponents a =
      ECRuntimeMOCO.epTournamentWinCount fitness opponents a :=
  ECRuntimeMOCO.epTournamentWinCount_strictMono fitness opponents a g hg

example (k : Nat) (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (g : Real → Real) (hg : StrictMono g) :
    ECRuntimeMOCO.epTournamentTopK k (g ∘ fitness) draw =
      ECRuntimeMOCO.epTournamentTopK k fitness draw :=
  ECRuntimeMOCO.epTournamentTopK_strictMono k fitness draw g hg

example (k q : Nat) (fitness : Fin (2 * k) → Real)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (g : Real → Real) (hg : StrictMono g) :
    ECRuntimeMOCO.epTournamentSurvivorPMF
      k q (g ∘ fitness) hadmissible =
    ECRuntimeMOCO.epTournamentSurvivorPMF k q fitness hadmissible :=
  ECRuntimeMOCO.epTournamentSurvivorPMF_strictMono
    k q fitness hadmissible g hg

end ECRuntimeMOCOTest
