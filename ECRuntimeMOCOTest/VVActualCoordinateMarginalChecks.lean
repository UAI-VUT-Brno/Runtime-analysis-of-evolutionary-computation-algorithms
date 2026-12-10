import ECRuntimeMOCO.VVActualCoordinateMarginal
open MeasureTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
    Measure.map
      (fun history : ECRuntime.FiniteTrajectory State (t + 1) =>
        history ⟨t, Nat.lt_succ_self t⟩)
      (ECRuntime.finiteTrajectoryMeasure P hP (t + 1) start) :=
  ECRuntimeMOCO.vvActualCoordinateMarginal_eq_finiteEndpoint P hP start t
end ECRuntimeMOCOTest
