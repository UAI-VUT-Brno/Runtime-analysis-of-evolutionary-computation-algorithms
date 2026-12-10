import ECRuntimeMOCO.MarkovTargetKernel
import ECRuntimeMOCO.Rudolph1996Proofs

/-!
# C1: bridges from Mathlib Markov kernels to finite-time hitting bounds

The hypotheses distinguish (a) a genuinely normalized and measurable kernel,
(b) elitist target absorption, and (c) target-entry probability.  No theorem
here assumes that a mere family of measures is an Ionescu--Tulcea process.
The general measurable-space process-level convergence proof remains open.
-/

namespace ECRuntimeMOCO

/-- Elitist absorption of a normalized Mathlib Markov kernel is preserved
by the lightweight transition adapter. -/
theorem MarkovTargetKernel.absorbsTarget_asTargetTransition
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1) :
    absorbsTarget model.asTargetTransition := by
  intro x hx
  exact habs x hx

/-- The precise finite-state theorem already established in ECRuntime
also applies when a smaller success probability is chosen.  In particular
it does not require the target itself to be absorbing (hitting is first-entry). -/
theorem finiteTarget_geometricTail_of_smaller_uniformEntry
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State) (target : Set State)
    [DecidablePred (fun z : State => z ∈ target)]
    (hP : ECRuntime.IsStochastic P)
    (δ small : unitInterval)
    (hsmall : (small : Real) ≤ (δ : Real))
    (hentry : ∀ x, x ∉ target →
      (δ : Real) ≤ ECRuntime.finiteEventMass (P x) (fun y => y ∈ target))
    (x : State) (hx : x ∉ target) :
    ECRuntime.HasGeometricTailBound
      (ECRuntime.transitionTrajectoryMeasure P hP x)
      (ECRuntime.transitionTrajectoryFirstHittingTime target x)
      small := by
  apply finiteTarget_geometricTail_of_uniformEntry P target hP small
    (fun z hz => le_trans hsmall (hentry z hz)) x hx

end ECRuntimeMOCO
