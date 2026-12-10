import ECRuntimeMOCO.RudolphActualJointSuccessor
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State =>
        (Preorder.frestrictLe t path, path (t + 1)))
      (model.homogeneousTrajectoryLaw start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
       (fun k => model.homogeneousHistoryKernel k) 0 t)
       (fun _ : Finset.Iic 0 => start)).compProd
       (model.homogeneousHistoryKernel t) :=
  model.homogeneousTrajectoryLaw_jointSuccessor start t
end ECRuntimeMOCOTest
