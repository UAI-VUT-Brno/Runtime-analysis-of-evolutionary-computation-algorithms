import ECRuntimeMOCO.VVActualKernelPowerWindow

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCOTest

example {State : Type*} [MeasurableSpace State]
    (κ : Kernel State State) (start : State) (t : Nat) :
    (κ ^ t) start =
      ((fun μ : Measure State => μ.bind κ)^[t]) (Measure.dirac start) :=
  ECRuntimeMOCO.vvKernelPower_eq_iteratedBind κ start t

example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat)
    (target : Set State) (htarget : MeasurableSet target) :
    ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start
      {path : Nat → State | path t ∈ target} =
    ((ECRuntime.transitionKernel P hP) ^ t) start target :=
  ECRuntimeMOCO.vvActual_coordinate_event_eq_kernelPow
    P hP start t target htarget

example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∀ start : State,
      0 < ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start
        (ECRuntimeMOCO.VisitsWithin
          (fun path : Nat → State => fun k => path k) target N) :=
  ECRuntimeMOCO.vvActual_irreducible_window_hit_pos
    P hP reference target htarget hpositive

end ECRuntimeMOCOTest
