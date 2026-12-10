import ECRuntimeMOCO.VVFiniteObservationProcess
import ECRuntime.TrajectoryFirstHittingTime

/-!
# M1 / Rudolph--Agapie (2000), Stage 556: genuine hitting-time semantics

Rather than introducing another postulated law of observation paths, reuse
ECRuntime's Ionescu--Tulcea trajectory construction and its certified
identification of the expectation of a *first-hitting time* with `runtimeSup`.
This applies to any measurable finite target (including an individual Pareto
objective vector). The irreducibility/elitist-archive assumptions needed for
full-front convergence must still be discharged for the actual algorithm.
-/

open MeasureTheory
attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The expected time of the FIRST visit to an arbitrary finite-state target
under the concrete observation chain is exactly ECRuntime's unrestricted
runtime. This is a path-space identity, not an assumed marginal equality. -/
theorem vvFiniteObservation_firstHitting_integral_eq_runtimeSup
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (target : Set State) [DecidablePred (fun x => x ∈ target)]
    (start : State) :
    (∫⁻ path : Nat → State,
       ECRuntime.transitionTrajectoryFirstHittingTime target start path
       ∂vvFiniteObservationPathLaw P hP start) =
      ECRuntime.runtimeSup P target start := by
  simpa only [vvFiniteObservationPathLaw] using
    (ECRuntime.transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup
      P target hP start)

/-- In particular, first-hitting-time semantics are available for one
specified Pareto value on any finite stochastic observation chain. -/
theorem vvFiniteObservation_singleton_firstHitting_integral
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (v start : State) :
    (∫⁻ path : Nat → State,
       ECRuntime.transitionTrajectoryFirstHittingTime ({v} : Set State) start path
       ∂vvFiniteObservationPathLaw P hP start) =
      ECRuntime.runtimeSup P ({v} : Set State) start := by
  classical
  exact vvFiniteObservation_firstHitting_integral_eq_runtimeSup
    P hP ({v} : Set State) start

end ECRuntimeMOCO
