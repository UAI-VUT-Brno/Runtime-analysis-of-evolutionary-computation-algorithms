import ECRuntimeMOCO.CauchySourceTaggedPopulationSize
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @epSourceSelectedTaggedIndividuals_card
#check @epSourceTournamentTaggedPopulation_card
example (k d : Nat) (parents offspring : Fin k → RealPoint d)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (epSourceSelectedTaggedIndividuals k d parents offspring
        (epTournamentTopK k fitness draw)).card = k :=
  epSourceTournamentTaggedPopulation_card k d parents offspring fitness draw
end ECRuntimeMOCOTest
