import ECRuntimeMOCO.VVTimeZeroTrajMeasureBridge
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) :
    ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start =
      Kernel.trajMeasure (Measure.dirac start)
        (fun t => ECRuntime.transitionHistoryKernel P hP t) :=
  ECRuntimeMOCO.vvFiniteObservationPathLaw_eq_trajMeasure P hP start
end ECRuntimeMOCOTest
