import ECRuntimeMOCO.CauchyTournamentNonabsorbingTies

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @epTournament_not_universally_best_retaining
example :
    ¬ ∀ draw : Fin 6 → Finset (Fin 6),
      0 < epTournamentJointOpponentWeight 3 1 draw →
      (0 : Fin 6) ∈ epTournamentTopK 3 epTiedOptimumWitnessFitness draw ∨
      (1 : Fin 6) ∈ epTournamentTopK 3 epTiedOptimumWitnessFitness draw :=
  epTournament_not_universally_best_retaining
end ECRuntimeMOCOTest
