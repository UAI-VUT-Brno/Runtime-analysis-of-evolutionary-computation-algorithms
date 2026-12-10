import ECRuntimeMOCO.VVFiniteObservationProcess
import ECRuntime.GenericFiniteCylinderMarginal

/-!
# M1 / Stage 641: exact finite-cylinder law of the source observation process

The finite-state VV observation process is the actual stochastic trajectory
constructed by ECRuntime's Markov kernel, not an independent sequence.
Its finite-coordinate events can therefore be computed by the explicit
finite-path weights already certified by ECRuntime. This is the missing
finite-cylinder interface needed before proving Markov block restart tails.
A conditional *block survival* recurrence is not inferred from this alone.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Every measurable event involving a fixed finite post-initial observation
history has exactly the corresponding finite Markov-chain path probability. -/
theorem vvFiniteObservationPathLaw_cylinder_eq_finite
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat)
    (event : Set (ECRuntime.FiniteTrajectory State t))
    (hevent : MeasurableSet event) :
    vvFiniteObservationPathLaw P hP start
      (ECRuntime.transitionTrajectoryTail t ⁻¹' event) =
        ECRuntime.finiteTrajectoryMeasure P hP t start event := by
  exact ECRuntime.proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure
    P hP start t event hevent

/-- In particular, the state at physical time `t+1` has the last-coordinate
marginal of the genuine `(t+1)`-step finite Markov trajectory. -/
theorem vvFiniteObservationPathLaw_time_succ_eq_finite
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State)
    (t : Nat) (target : Set State) (htarget : MeasurableSet target) :
    vvFiniteObservationPathLaw P hP start
      {path : Nat → State | path (t + 1) ∈ target} =
      ECRuntime.finiteTrajectoryMeasure P hP (t + 1) start
        {history : ECRuntime.FiniteTrajectory State (t + 1) |
          history ⟨t, Nat.lt_succ_self t⟩ ∈ target} := by
  have hmeas : MeasurableSet
      {history : ECRuntime.FiniteTrajectory State (t + 1) |
        history ⟨t, Nat.lt_succ_self t⟩ ∈ target} :=
    htarget.preimage (measurable_pi_apply
      (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)))
  exact vvFiniteObservationPathLaw_cylinder_eq_finite
    P hP start (t + 1) _ hmeas

end ECRuntimeMOCO
