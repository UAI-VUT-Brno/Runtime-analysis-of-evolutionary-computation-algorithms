import ECRuntimeMOCO.RudolphActualNextStateMarginal
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
      (((Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start)).compProd
        (model.homogeneousHistoryKernel t)) :=
  model.homogeneousTrajectoryLaw_nextStateMarginal_joint start t
end ECRuntimeMOCOTest
