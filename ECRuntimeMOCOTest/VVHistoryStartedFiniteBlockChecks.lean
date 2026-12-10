import ECRuntimeMOCO.VVHistoryStartedFiniteBlock

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (t m : Nat) (history : (i : Finset.Iic t) → State) :
    Measure.map (Preorder.frestrictLe (t + m))
      ((ECRuntimeMOCO.vvTimeIndexedHistoryKernel P hP t) history) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun s => ECRuntime.transitionHistoryKernel P hP s) t (t + m)) history :=
  ECRuntimeMOCO.vvHistoryStarted_finiteBlock_joint_law
    P hP t m history
end ECRuntimeMOCOTest
