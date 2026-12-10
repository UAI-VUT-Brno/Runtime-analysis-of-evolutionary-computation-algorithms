import ECRuntimeMOCO.RudolphDiracTrajMeasureBridge
open MeasureTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (start : State) :
    model.homogeneousTrajectoryLaw start =
      model.homogeneousTrajectoryKernel (fun _ : Finset.Iic 0 => start) :=
  model.homogeneousTrajectoryLaw_eq_kernelStart start
end ECRuntimeMOCOTest
