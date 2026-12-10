import ECRuntimeMOCO.VVActualNextStateHistoryBind
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
       (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
       (ECRuntime.transitionInitialHistory start)).bind
       (ECRuntime.transitionHistoryKernel P hP t) :=
  ECRuntimeMOCO.vvActual_nextStateMarginal_historyBind P hP start t
end ECRuntimeMOCOTest
