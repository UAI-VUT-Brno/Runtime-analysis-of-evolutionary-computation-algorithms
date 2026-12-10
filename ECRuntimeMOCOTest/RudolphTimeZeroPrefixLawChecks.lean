import ECRuntimeMOCO.RudolphTimeZeroPrefixLaw
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (t : Nat) :
    model.homogeneousTrajectoryKernel.map (Preorder.frestrictLe t) =
      Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t :=
  model.homogeneousTrajectoryKernel_prefix t
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (Preorder.frestrictLe t)
      (model.homogeneousTrajectoryKernel (fun _ : Finset.Iic 0 => start)) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start) :=
  model.homogeneousTrajectoryKernel_start_prefix start t
end ECRuntimeMOCOTest
