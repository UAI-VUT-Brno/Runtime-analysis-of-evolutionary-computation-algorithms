import ECRuntimeMOCO.VVTimeZeroTrajMeasureBridge
import ECRuntimeMOCO.HomogeneousTrajJointSuccessor

/-!
M1 B2: exact joint history/next observation law of the original
finite-state VV Markov observation process. The result can be projected to
obtain the all-time marginal recursion, with the true homogeneous matrix.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- No assumed all-time marginal: this is the actual VV path measure.
The right-hand side uses the certified original transition history kernel. -/
theorem vvActual_jointSuccessor
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State =>
        (Preorder.frestrictLe t path, path (t + 1)))
      (vvFiniteObservationPathLaw P hP start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
       (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
       (ECRuntime.transitionInitialHistory start)).compProd
      (ECRuntime.transitionHistoryKernel P hP t) := by
  unfold vvFiniteObservationPathLaw
    ECRuntime.transitionTrajectoryMeasure ECRuntime.transitionTrajectoryKernel
  exact homogeneousTraj_jointSuccessor
    (fun k => ECRuntime.transitionHistoryKernel P hP k)
    (ECRuntime.transitionInitialHistory start) t

end ECRuntimeMOCO
