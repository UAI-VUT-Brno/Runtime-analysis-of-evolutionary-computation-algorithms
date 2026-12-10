import ECRuntimeMOCO.VVFiniteBlockPositivity
import ECRuntimeMOCO.VVFiniteObservationProcess

/-!
# M1 / Stage 666: irreducibility to positive actual-window hitting

This bridge instantiates the finite-state irreducibility/finite-window
hitting theorem with the *actual* observation trajectory of the VV chain.
Its hypothesis is the all-time kernel-power marginal identity, not an
independent-observation approximation. Establishing that identity for the
constructed finite-state path measure remains a separately auditable goal.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Every positive-reference-measure target is visited with positive
probability in a common finite window, uniformly over starting states.
The actual path-space marginal identification is stated explicitly. -/
theorem vvFiniteObservationPathLaw_irreducible_window_hit_pos
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)]
    (hmarginal : ∀ (start : State) (k : Nat),
      vvFiniteObservationPathLaw P hP start
        {path : Nat → State | path k ∈ target} =
      ((ECRuntime.transitionKernel P hP) ^ k) start target) :
    ∃ N : Nat, ∀ start : State,
      0 < vvFiniteObservationPathLaw P hP start
        (VisitsWithin (fun path : Nat → State => fun k => path k) target N) := by
  exact finiteIrreducibleKernel_window_hit_pos
    (ECRuntime.transitionKernel P hP) reference target htarget hpositive
    (fun start => vvFiniteObservationPathLaw P hP start)
    (fun path k => path k) hmarginal

end ECRuntimeMOCO
