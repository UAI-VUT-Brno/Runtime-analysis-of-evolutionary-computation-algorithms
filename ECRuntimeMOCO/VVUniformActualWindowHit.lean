import ECRuntimeMOCO.VVFiniteWindowHitLaw
import ECRuntimeMOCO.VVUniformFiniteAccess

/-!
# M1 / Stage 656: a uniform bound for the genuine finite observation law

Uniform positivity of the *explicit finite Markov trajectory* event over
all initial states and front points can be converted into one positive
constant for the actual infinite observation law. The reduction uses
finiteness, and does not assume independence or aperiodicity. Deriving
finite-window positivity from the paper's irreducibility hypotheses is
still a separate obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Uniformize the finite-window hit masses of the actual Markov observation
process over every starting state and every element of a finite front. -/
theorem vvFiniteObservationPathLaw_uniform_front_hit
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (front : Finset State) (t : Nat)
    (hfinite : ∀ (start v : State), v ∈ front →
      0 < ECRuntime.finiteTrajectoryMeasure P hP t start
        {history : ECRuntime.FiniteTrajectory State t |
          ∃ i : Fin t, history i = v}) :
    ∃ delta : ENNReal, 0 < delta ∧
      ∀ (start v : State), v ∈ front →
        delta ≤ vvFiniteObservationPathLaw P hP start
          {path : Nat → State | ∃ i : Fin t, path (i.val + 1) = v} := by
  classical
  let mass : (State × {v : State // v ∈ front}) → ENNReal :=
    fun z => ECRuntime.finiteTrajectoryMeasure P hP t z.1
      {history : ECRuntime.FiniteTrajectory State t |
        ∃ i : Fin t, history i = z.2.1}
  obtain ⟨delta, hdelta, hbound⟩ :=
    finite_positive_mass_uniform_lower mass (by
      intro z
      exact hfinite z.1 z.2.1 z.2.2)
  refine ⟨delta, hdelta, ?_⟩
  intro start v hv
  rw [vvFiniteObservationPathLaw_hit_first_eq_finite]
  exact hbound (start, ⟨v, hv⟩)

end ECRuntimeMOCO
