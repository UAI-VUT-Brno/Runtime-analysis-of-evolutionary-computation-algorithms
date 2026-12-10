import ECRuntimeMOCO.Rudolph1996Proofs
import ECRuntime.LevelExitDomination

/-!
# C1: bona fide finite-state hitting-time stochastic domination

This connects the verified first-entry survival bound to the established
ECRuntime geometric waiting-time law. It is a mathematically meaningful
finite-state specialization of the Rudolph (1996) convergence strategy, not
his general measurable-space convergence theorem. Mathlib's geometric
probability measure is reused through the original ECRuntime library.
-/

namespace ECRuntimeMOCO

/-- From any state outside the target, uniform positive entry probability
implies natural-threshold domination of the actual first hitting time by
the normalized one-based geometric waiting-time distribution. -/
theorem finiteTarget_domination_by_geometricWaitingMeasure
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State) (target : Set State)
    [DecidablePred (fun z : State => z ∈ target)]
    (hP : ECRuntime.IsStochastic P) (delta : unitInterval)
    (hdelta : delta ≠ 0)
    (hentry : ∀ z, z ∉ target →
      (delta : Real) ≤ ECRuntime.finiteEventMass (P z)
        (fun y => y ∈ target))
    (x : State) (hx : x ∉ target) :
    ECRuntime.NatTailDominated
      (ECRuntime.transitionTrajectoryMeasure P hP x)
      (ECRuntime.transitionTrajectoryFirstHittingTime target x)
      (ECRuntime.geometricWaitingMeasure delta) id := by
  apply ECRuntime.natTailDominated_geometricWaitingMeasure_of_hasGeometricTailBound
    (ECRuntime.transitionTrajectoryMeasure P hP x)
    (ECRuntime.transitionTrajectoryFirstHittingTime target x)
    delta hdelta
  exact finiteTarget_geometricTail_of_uniformEntry
    P target hP delta hentry x hx

/-- The same finite-state bound expressed on the geometric failure-count
sample space, with its one-based waiting-time observable. -/
theorem finiteTarget_domination_by_geometricWaitingTime
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State) (target : Set State)
    [DecidablePred (fun z : State => z ∈ target)]
    (hP : ECRuntime.IsStochastic P) (delta : unitInterval)
    (hdelta : delta ≠ 0)
    (hentry : ∀ z, z ∉ target →
      (delta : Real) ≤ ECRuntime.finiteEventMass (P z)
        (fun y => y ∈ target))
    (x : State) (hx : x ∉ target) :
    ECRuntime.NatTailDominated
      (ECRuntime.transitionTrajectoryMeasure P hP x)
      (ECRuntime.transitionTrajectoryFirstHittingTime target x)
      (ECRuntime.geometricFailureMeasure delta)
      ECRuntime.geometricWaitingTime := by
  apply ECRuntime.natTailDominated_geometricWaitingTime_of_hasGeometricTailBound
    (ECRuntime.transitionTrajectoryMeasure P hP x)
    (ECRuntime.transitionTrajectoryFirstHittingTime target x)
    delta hdelta
  exact finiteTarget_geometricTail_of_uniformEntry
    P target hP delta hentry x hx

end ECRuntimeMOCO
