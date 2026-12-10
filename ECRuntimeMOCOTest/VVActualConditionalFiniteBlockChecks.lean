import ECRuntimeMOCO.VVActualConditionalFiniteBlock

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCOTest

#check @ECRuntimeMOCO.vvActual_condDistrib_finiteBlock_eq_partialTraj_ae

example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State] [StandardBorelSpace State] [Nonempty State]
    (P : ECRuntime.TransitionMatrix State) (hP : ECRuntime.IsStochastic P)
    (start : State) (t m : Nat) :
    condDistrib (Preorder.frestrictLe (t + m)) (Preorder.frestrictLe t)
        (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =ᵐ[
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start).map
        (Preorder.frestrictLe t)]
      Kernel.partialTraj (X := fun _ : Nat => State)
        (fun s => ECRuntime.transitionHistoryKernel P hP s) t (t + m) :=
  ECRuntimeMOCO.vvActual_condDistrib_finiteBlock_eq_partialTraj_ae P hP start t m

end ECRuntimeMOCOTest
