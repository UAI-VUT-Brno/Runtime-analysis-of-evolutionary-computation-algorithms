import ECRuntimeMOCO.RudolphActualConditionalNextState
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    [StandardBorelSpace State] [Nonempty State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) :
    (fun history => ProbabilityTheory.condDistrib
      (fun path : Nat → State => path (t + 1))
      (Preorder.frestrictLe t)
      (model.homogeneousTrajectoryLaw start) history) =ᵐ[
      Measure.map (Preorder.frestrictLe t)
        (model.homogeneousTrajectoryLaw start)]
      (fun history => model.homogeneousHistoryKernel t history) :=
  model.actual_homogeneous_condDistrib_next_ae start t
end ECRuntimeMOCOTest
