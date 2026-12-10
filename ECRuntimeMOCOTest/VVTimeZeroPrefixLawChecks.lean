import ECRuntimeMOCO.VVTimeZeroPrefixLaw
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (Preorder.frestrictLe t)
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
        (ECRuntime.transitionInitialHistory start) :=
  ECRuntimeMOCO.vvFiniteObservationPathLaw_prefix P hP start t
end ECRuntimeMOCOTest
