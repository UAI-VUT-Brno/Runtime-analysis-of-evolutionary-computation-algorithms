import ECRuntimeMOCO.VVActualKernelPowerWindow
import ECRuntimeMOCO.VVUniformFiniteAccess

/-!
# M1-B3b — quantitative window minorization for genuine VV trajectories

Pass A. The repaired actual-kernel-power marginal identifies the genuine
Ionescu--Tulcea observation with the iterated finite kernel at every time.
Irreducibility then guarantees positive probability of visiting the given
measurable positive-reference target in a common finite window, from each
initial state. Since the state space is finite, the minimum of these
strictly positive *path-event* masses is positive. Unlike a sum of time
marginals, this is a genuine probability minorant for the union event.
Periodicity, repeated observations and dependence between observations
are allowed. Conditional restarting from the actual past remains B4.

Pass B. Reuse `vvActual_irreducible_window_hit_pos` and the already certified
`finite_positive_mass_uniform_lower`, without a new stochastic axiom.
Unverified until the independent HPC build/type/axiom checks pass.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- A single positive mass works for every start for the actual finite VV
trajectory's visit to a positive-reference target in a common window. -/
theorem vvActual_irreducible_uniform_window_hit
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∃ delta : ENNReal, 0 < delta ∧
      ∀ start : State,
        delta ≤ vvFiniteObservationPathLaw P hP start
          (VisitsWithin (fun path : Nat → State => fun k => path k) target N) := by
  obtain ⟨N, hpositiveWindow⟩ :=
    vvActual_irreducible_window_hit_pos
      P hP reference target htarget hpositive
  obtain ⟨delta, hdelta, hlower⟩ :=
    finite_positive_mass_uniform_lower
      (fun start : State => vvFiniteObservationPathLaw P hP start
        (VisitsWithin (fun path : Nat → State => fun k => path k) target N))
      hpositiveWindow
  exact ⟨N, delta, hdelta, hlower⟩

end ECRuntimeMOCO
