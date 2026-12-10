import ECRuntimeMOCO.RudolphActualAllTimeMarginal

/-! Exact source-algorithm all-time marginal identification, general State. -/
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory

example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryLaw start) =
      model.iteratedLaw (Measure.dirac start) t :=
  model.homogeneousTrajectoryLaw_marginal_eq_iteratedLaw start t

end ECRuntimeMOCOTest
