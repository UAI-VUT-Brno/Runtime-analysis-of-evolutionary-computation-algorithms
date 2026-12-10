import ECRuntimeMOCO.RudolphHistoryLastRowExact
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    model.homogeneousHistoryKernel t history =
      model.kernel (history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) :=
  model.homogeneousTrajectory_historyRow_eq t history
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    (Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryLaw start)).bind model.kernel :=
  model.homogeneousTrajectoryLaw_stateMarginalRecursion start t
end ECRuntimeMOCOTest
