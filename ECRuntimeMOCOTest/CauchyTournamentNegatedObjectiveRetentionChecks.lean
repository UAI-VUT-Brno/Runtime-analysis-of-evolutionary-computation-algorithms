import ECRuntimeMOCO.CauchyTournamentNegatedObjectiveRetention

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest

example (k q : Nat) (hk : 0 < k)
    (hadmissible : ECRuntimeMOCO.epTournamentSamplingAdmissible k q)
    (objective : Fin (2 * k) → Real)
    (a : Fin (2 * k))
    (hmin : ∀ b, b ≠ a → objective a < objective b)
    (survivors : Finset (Fin (2 * k)))
    (hmissing : a ∉ survivors) :
    ECRuntimeMOCO.epTournamentSurvivorKernel k q hadmissible
      (fun i => -objective i) {survivors} = 0 :=
  ECRuntimeMOCO.epTournamentNegatedObjective_no_missing_unique_minimizer
    k q hk hadmissible objective a hmin survivors hmissing

end ECRuntimeMOCOTest
