import ECRuntimeMOCO.VVTimeZeroPrefixLaw
import ECRuntimeMOCO.VVFiniteTrajectoryCylinderBridge

/-!
M1 B2, mathematical pass: The arbitrary-time single-coordinate law of the
*original* observation process is the endpoint pushforward of the verified
finite Markov-trajectory law. This is a measure equality for every event,
not a bound for one chosen target or a time-restarted process.

Lean pass: use the certified finite-cylinder bridge, `Measure.ext`, and
`Measure.map_apply` with measurable coordinate evaluations. Open next:
identify this endpoint pushforward with the recursive matrix-power law.
-/
open MeasureTheory
namespace ECRuntimeMOCO

theorem vvActualCoordinateMarginal_eq_finiteEndpoint
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (vvFiniteObservationPathLaw P hP start) =
    Measure.map
      (fun history : ECRuntime.FiniteTrajectory State (t + 1) =>
        history ⟨t, Nat.lt_succ_self t⟩)
      (ECRuntime.finiteTrajectoryMeasure P hP (t + 1) start) := by
  apply Measure.ext
  intro event hevent
  rw [Measure.map_apply (measurable_pi_apply (t + 1)) hevent]
  rw [Measure.map_apply
    (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))) hevent]
  exact vvFiniteObservationPathLaw_time_succ_eq_finite
    P hP start t event hevent

end ECRuntimeMOCO
