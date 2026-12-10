import ECRuntimeMOCO.VVFiniteFrontCommonWindow
import ECRuntime.TransitionKernel

/-!
# M1 / Stage 551: concrete finite Markov observation process

Rudolph--Agapie assumes an irreducible finite observation chain.  Instead
of assuming arbitrary path laws, instantiate the finite Markov process
that ECRuntime already constructs using Mathlib's Ionescu--Tulcea kernel.
The resulting probability measure and one-step transition matrix are
canonical.  Linking all-time target marginals and conditional window
survival to the path measure is the remaining research step.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- The actual infinite-trajectory probability law associated with a
finite, stochastic observation transition matrix. -/
noncomputable def vvFiniteObservationPathLaw
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) :
    Measure (Nat → State) :=
  ECRuntime.transitionTrajectoryMeasure P hP start

/-- The observations have a normalized process law, including for
periodic and reducible matrices; irreducibility is a separate hypothesis. -/
theorem vvFiniteObservationPathLaw_probability
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) :
    IsProbabilityMeasure (vvFiniteObservationPathLaw P hP start) := by
  unfold vvFiniteObservationPathLaw
  infer_instance

/-- Reuse the exact finite ECRuntime transition kernel as a normalized
Mathlib model with a measurable target: no novel stochastic axiom. -/
noncomputable def vvFiniteObservationTargetModel
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (target : Set State) (htarget : MeasurableSet target) :
    MarkovTargetKernel State := by
  letI : IsMarkovKernel (ECRuntime.transitionKernel P hP) := inferInstance
  exact ⟨ECRuntime.transitionKernel P hP, inferInstance, target, htarget⟩

/-- The finite observation model assigns exactly the original matrix
entry to a singleton next-state event. -/
theorem vvFiniteObservationTargetModel_singleton
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (target : Set State) (htarget : MeasurableSet target)
    (x y : State) :
    (vvFiniteObservationTargetModel P hP target htarget).kernel x {y} =
      ENNReal.ofReal (P x y) := by
  simpa [vvFiniteObservationTargetModel] using
    (ECRuntime.transitionKernel_singleton P hP x y)

end ECRuntimeMOCO
