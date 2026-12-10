import ECRuntimeMOCO.RudolphActualJointSuccessor

/-!
C1-B2: project the genuine general-state homogeneous trajectory's
history/next-state joint distribution, without assuming conditional
independence or a separate path law. Next: the same-process homogeneous
kernel composition recursion and source theorem's absorption hypothesis.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The original homogeneous path law's (t+1) coordinate marginal is
the second marginal of the verified joint successor distribution. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_nextStateMarginal_joint
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
      (((Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start)).compProd
        (model.homogeneousHistoryKernel t)) := by
  calc
    _ = Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
          (Measure.map (fun path : Nat → State =>
            (Preorder.frestrictLe t path, path (t + 1)))
            (model.homogeneousTrajectoryLaw start)) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
    _ = _ := congrArg
      (Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2))
      (model.homogeneousTrajectoryLaw_jointSuccessor start t)

end ECRuntimeMOCO
