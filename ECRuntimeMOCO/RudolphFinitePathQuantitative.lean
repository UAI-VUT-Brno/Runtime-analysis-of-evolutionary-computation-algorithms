import ECRuntimeMOCO.RudolphIonescuTulceaPathLaw
import ECRuntimeMOCO.RudolphFiniteStochasticDomination
import ECRuntimeMOCO.VVFiniteRuntimeSemantics

/-!
# C1 / Stage 614: actual finite Markov trajectories and geometric hitting

The genuine Ionescu--Tulcea trajectory measure constructed from a finite
stochastic matrix satisfies *both* the exact first-hitting-time expectation
identity and geometric stochastic domination when the entry condition is
uniform. This is an unconditional finite-state stochastic result: the
full Rudolph (1996) general-state process construction still requires a
homogeneous-kernel marginal identification.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The *same actual* finite Markov path distribution simultaneously has
certified first-hit expected-runtime semantics and geometric waiting-time
stochastic domination. No postulated path measure or path marginals. -/
theorem finiteMarkovTarget_path_runtime_and_geometric_domination
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State) (target : Set State)
    [DecidablePred (fun z : State => z ∈ target)]
    (hP : ECRuntime.IsStochastic P)
    (delta : unitInterval) (hdelta : delta ≠ 0)
    (hentry : ∀ z, z ∉ target →
      (delta : Real) ≤ ECRuntime.finiteEventMass (P z)
        (fun y => y ∈ target))
    (start : State) (hstart : start ∉ target) :
    (∫⁻ path : Nat → State,
      ECRuntime.transitionTrajectoryFirstHittingTime target start path
        ∂vvFiniteObservationPathLaw P hP start) =
      ECRuntime.runtimeSup P target start ∧
    ECRuntime.NatTailDominated
      (vvFiniteObservationPathLaw P hP start)
      (ECRuntime.transitionTrajectoryFirstHittingTime target start)
      (ECRuntime.geometricWaitingMeasure delta) id := by
  constructor
  · exact vvFiniteObservation_firstHitting_integral_eq_runtimeSup
      P hP target start
  · simpa only [vvFiniteObservationPathLaw] using
      (finiteTarget_domination_by_geometricWaitingMeasure
        P target hP delta hdelta hentry start hstart)

end ECRuntimeMOCO
