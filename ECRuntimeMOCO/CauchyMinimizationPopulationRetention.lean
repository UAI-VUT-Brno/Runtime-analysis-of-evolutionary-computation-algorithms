import ECRuntimeMOCO.CauchyMinimizationPopulationTournament

/-!
C2-B3af: connect certified source-style measurable tournament on actual
continuous contestant arrays to the minimization-compatible survivor law.

Pass A. Under user-approved intended fitness=-objective and provided a
UNIQUE STRICT numerical minimizer among the 2*k contestants, the genuine
joint randomized tournament's surviving k indices always contain it.
A strict minimizer retained after survivor selection is a genuinely verified
operator property, but this does NOT imply absorption of an arbitrary
epsilon-optimal population state. Mutation, adaptive scales, and epsilon-set
invariance remain critical source obligations.

Pass B. Reuse certified `epTournamentNegatedObjective_no_missing_unique_minimizer`
and source population kernel; no surrogate tournament or assumed elitism.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- A unique strictly optimal continuous contestant cannot be omitted by a
source-style randomized survivor tournament under fitness=-objective. -/
theorem epMinimizationPopulationTournament_no_missing_strict_minimizer
    {State : Type*} [MeasurableSpace State]
    (k q : Nat) (hk : 0 < k)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : State → Real) (hobjective : Measurable objective)
    (population : Fin (2 * k) → State)
    (a : Fin (2 * k))
    (hmin : ∀ b, b ≠ a → objective (population a) < objective (population b))
    (survivors : Finset (Fin (2 * k))) (hmissing : a ∉ survivors) :
    epMinimizationPopulationTournamentKernel k q hadmissible
      objective hobjective population {survivors} = 0 := by
  change epTournamentSurvivorKernel k q hadmissible
    (fun i => -objective (population i)) {survivors} = 0
  exact epTournamentNegatedObjective_no_missing_unique_minimizer
    k q hk hadmissible (fun i => objective (population i)) a hmin
    survivors hmissing

end ECRuntimeMOCO
