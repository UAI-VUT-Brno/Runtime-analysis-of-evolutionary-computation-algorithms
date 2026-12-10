import ECRuntimeMOCO.RudolphHomogeneousCoordinateMarginal
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryKernel (fun _ : Finset.Iic 0 => start)) =
    Measure.map
      (fun history : (i : Finset.Iic t) → State =>
        history ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
      ((Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start)) :=
  model.homogeneousKernel_coordinateMarginal start t
end ECRuntimeMOCOTest
