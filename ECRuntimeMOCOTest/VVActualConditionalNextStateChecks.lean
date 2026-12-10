import ECRuntimeMOCO.VVActualConditionalNextState
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State] [StandardBorelSpace State]
    [Nonempty State] (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    (fun history => ProbabilityTheory.condDistrib
      (fun path : Nat → State => path (t + 1))
      (Preorder.frestrictLe t)
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) history) =ᵐ[
      Measure.map (Preorder.frestrictLe t)
        (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start)]
      (fun history => ECRuntime.transitionHistoryKernel P hP t history) :=
  ECRuntimeMOCO.vvActual_condDistrib_next_eq_transitionHistory_ae
    P hP start t
end ECRuntimeMOCOTest
