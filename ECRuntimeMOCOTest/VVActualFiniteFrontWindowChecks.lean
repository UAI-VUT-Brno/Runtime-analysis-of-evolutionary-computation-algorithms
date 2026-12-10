import ECRuntimeMOCO.VVActualFiniteFrontWindow
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (front : Finset State)
    (hmeas : ∀ v ∈ front, MeasurableSet ({v} : Set State))
    (hpositive : ∀ v ∈ front, 0 < reference ({v} : Set State))
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∃ delta : ENNReal, 0 < delta ∧
      ∀ (start v : State), v ∈ front →
        delta ≤ ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start
          (ECRuntimeMOCO.VisitsWithin
            (fun path : Nat → State => fun k => path k)
            ({v} : Set State) N) :=
  ECRuntimeMOCO.vvActual_irreducible_uniform_front_window
    P hP reference front hmeas hpositive
end ECRuntimeMOCOTest
