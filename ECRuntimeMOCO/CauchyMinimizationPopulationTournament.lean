import ECRuntimeMOCO.CauchyTournamentNegatedObjectiveRetention

/-!
C2-B3ae — measurable minimization-compatible source tournament on real
contestant populations.

Pass A: under the user's accepted intended convention, numerical tournament
fitness is the NEGATIVE of the minimization objective. A complete contestant
population of 2*k individuals is mapped measurably to its 2*k scores;
compose with the already certified *joint* q-opponent survivor Markov
kernel. This is an actual conditional survivor distribution on a continuous
population, not a deterministic best-k replacement or independent
opponent simplification. It is an indispensable selection component of the
source CEP/FEP joint variation-selection kernel; actual Gaussian/Cauchy
variation and positive adaptive step-size updates are still OPEN.

Pass B: reuse the owner-HPC-certified tournament kernel and Mathlib
`measurable_pi_iff`, `measurable_pi_apply`, `Kernel.measurable`.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Actual source-style randomized tournament on continuous contestants,
using the approved intended minimization score `-objective`. -/
noncomputable def epMinimizationPopulationTournamentKernel
    {State : Type*} [MeasurableSpace State]
    (k q : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : State → Real) (hobjective : Measurable objective) :
    Kernel (Fin (2 * k) → State) (Finset (Fin (2 * k))) := by
  classical
  let score : (Fin (2 * k) → State) → (Fin (2 * k) → Real) :=
    fun population i => -objective (population i)
  have hs : Measurable score := by
    apply measurable_pi_iff.mpr
    intro i
    exact (hobjective.comp (measurable_pi_apply i)).neg
  refine ⟨(fun population =>
    epTournamentSurvivorKernel k q hadmissible (score population)), ?_⟩
  exact (Kernel.measurable (epTournamentSurvivorKernel k q hadmissible)).comp hs

/-- The composed continuous-population survivor law is normalized; the
joint opponent draw remains exactly the published randomized tournament. -/
instance epMinimizationPopulationTournamentKernel_isMarkov
    {State : Type*} [MeasurableSpace State]
    (k q : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : State → Real) (hobjective : Measurable objective) :
    IsMarkovKernel
      (epMinimizationPopulationTournamentKernel k q hadmissible
        objective hobjective) := by
  refine ⟨fun population => ?_⟩
  change IsProbabilityMeasure
    (epTournamentSurvivorKernel k q hadmissible
      (fun i => -objective (population i)))
  infer_instance

end ECRuntimeMOCO
