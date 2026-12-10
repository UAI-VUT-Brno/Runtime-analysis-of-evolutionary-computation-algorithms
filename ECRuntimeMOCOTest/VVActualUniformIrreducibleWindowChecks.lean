import ECRuntimeMOCO.VVActualUniformIrreducibleWindow

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCOTest

example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∃ delta : ENNReal, 0 < delta ∧
      ∀ start : State,
        delta ≤ ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start
          (ECRuntimeMOCO.VisitsWithin
            (fun path : Nat → State => fun k => path k) target N) :=
  ECRuntimeMOCO.vvActual_irreducible_uniform_window_hit
    P hP reference target htarget hpositive

end ECRuntimeMOCOTest
