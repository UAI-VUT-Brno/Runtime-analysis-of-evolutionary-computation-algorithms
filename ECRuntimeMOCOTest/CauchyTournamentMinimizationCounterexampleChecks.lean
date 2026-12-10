import ECRuntimeMOCO.CauchyTournamentMinimizationCounterexample

namespace ECRuntimeMOCOTest
open MeasureTheory

example (q : Nat)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible 1 q)
    (fitness : Fin 2 → Real)
    (hmin : fitness 0 < fitness 1) :
    ECRuntimeMOCO.epTournamentSurvivorKernel 1 q hadmissible fitness
      {({0} : Finset (Fin 2))} = 0 :=
  ECRuntimeMOCO.epTournament_minimizer_lost_two_contestants
    q hadmissible fitness hmin

end ECRuntimeMOCOTest
