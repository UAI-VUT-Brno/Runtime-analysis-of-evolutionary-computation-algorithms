import ECRuntimeMOCO.VVHistoryLastRowExact
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    (ECRuntime.transitionHistoryKernel P hP t) history =
      (ECRuntime.transitionKernel P hP)
        (ECRuntime.transitionHistoryLast t history) :=
  ECRuntimeMOCO.vvActual_historyKernel_row_eq P hP t history
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
    (Measure.map (fun path : Nat → State => path t)
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start)).bind
        (ECRuntime.transitionKernel P hP) :=
  ECRuntimeMOCO.vvActual_nextState_stateMarginalRecursion P hP start t
end ECRuntimeMOCOTest
