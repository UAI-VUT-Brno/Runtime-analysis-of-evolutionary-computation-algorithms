import ECRuntimeMOCO.CauchyTournamentTiedOptimumLoss

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @epTiedOptimumWitnessFitness
#check @epTiedOptimumWitnessDraw
#check @epTiedOptimumWitnessDraw_legal
#check @epTiedOptimumWitnessDraw_positive_mass
#check @epTiedOptimumWitness_selected
#check @epTiedOptimumWitness_loses_all_best

example : ∀ i : Fin 6,
    epTiedOptimumWitnessDraw i ∈ epTournamentLegalOpponentSets 3 1 i :=
  epTiedOptimumWitnessDraw_legal

example : 0 < epTournamentJointOpponentWeight 3 1
    epTiedOptimumWitnessDraw :=
  epTiedOptimumWitnessDraw_positive_mass

example :
    epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw = ({2, 3, 4} : Finset (Fin 6)) :=
  epTiedOptimumWitness_selected

example :
    (0 : Fin 6) ∉ epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw /\
    (1 : Fin 6) ∉ epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw :=
  epTiedOptimumWitness_loses_all_best
end ECRuntimeMOCOTest
