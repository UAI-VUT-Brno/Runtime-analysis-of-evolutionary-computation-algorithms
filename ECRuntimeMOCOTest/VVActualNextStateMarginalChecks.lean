import ECRuntimeMOCO.VVActualNextStateMarginal
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
    Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
      (((Kernel.partialTraj (X := fun _ : Nat => State)
         (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
         (ECRuntime.transitionInitialHistory start)).compProd
        (ECRuntime.transitionHistoryKernel P hP t)) :=
  ECRuntimeMOCO.vvActual_nextStateMarginal_joint P hP start t
end ECRuntimeMOCOTest
