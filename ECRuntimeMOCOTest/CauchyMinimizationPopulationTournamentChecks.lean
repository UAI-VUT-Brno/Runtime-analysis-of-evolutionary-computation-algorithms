import ECRuntimeMOCO.CauchyMinimizationPopulationTournament
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @epMinimizationPopulationTournamentKernel
#check @epMinimizationPopulationTournamentKernel_isMarkov
example {State : Type*} [MeasurableSpace State]
    (k q : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : State → Real) (hobjective : Measurable objective) :
    IsMarkovKernel
      (epMinimizationPopulationTournamentKernel k q hadmissible
        objective hobjective) :=
  epMinimizationPopulationTournamentKernel_isMarkov
    k q hadmissible objective hobjective
end ECRuntimeMOCOTest
