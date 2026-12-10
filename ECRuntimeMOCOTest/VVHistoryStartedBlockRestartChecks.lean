import ECRuntimeMOCO.VVHistoryStartedBlockRestart

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t m r : Nat) :
    ((ECRuntimeMOCO.vvTimeIndexedHistoryKernel P hP (t + m)).map
        (Preorder.frestrictLe ((t + m) + r))).comp
      ((ECRuntimeMOCO.vvTimeIndexedHistoryKernel P hP t).map
        (Preorder.frestrictLe (t + m))) =
    (ECRuntimeMOCO.vvTimeIndexedHistoryKernel P hP t).map
      (Preorder.frestrictLe ((t + m) + r)) :=
  ECRuntimeMOCO.vvHistoryStarted_block_restart P hP t m r
end ECRuntimeMOCOTest
