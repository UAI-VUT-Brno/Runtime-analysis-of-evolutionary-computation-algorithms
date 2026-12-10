import ECRuntimeMOCO.RudolphActualNextStateHistoryBind
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
      (fun k => model.homogeneousHistoryKernel k) 0 t)
      (fun _ : Finset.Iic 0 => start)).bind
        (model.homogeneousHistoryKernel t) :=
  model.homogeneousTrajectoryLaw_nextState_historyBind start t
end ECRuntimeMOCOTest
