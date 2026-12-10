import ECRuntimeMOCO.CauchyMinimizationPopulationRetention
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory
#check @epMinimizationPopulationTournament_no_missing_strict_minimizer
example {State : Type*} [MeasurableSpace State]
    (k q : Nat) (hk : 0 < k)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : State → Real) (hobjective : Measurable objective)
    (population : Fin (2 * k) → State) (a : Fin (2 * k))
    (hmin : ∀ b, b ≠ a → objective (population a) < objective (population b))
    (survivors : Finset (Fin (2 * k))) (hmissing : a ∉ survivors) :
    epMinimizationPopulationTournamentKernel k q hadmissible
      objective hobjective population {survivors} = 0 :=
  epMinimizationPopulationTournament_no_missing_strict_minimizer
    k q hk hadmissible objective hobjective population a hmin survivors hmissing
end ECRuntimeMOCOTest
