import ECRuntimeMOCO.VVFiniteTrajectoryCylinderBridge

/-!
# M1 / Stage 646: exact finite-window avoidance law of genuine observations

Stage 641 identifies arbitrary measurable finite cylinders. Here the
unobserved-target event for the first t post-initial Markov observations is
identified with its explicit finite-path law. This is the concrete probability
object needed for block-restart contraction; no independence of observations
is assumed and no irreducibility-to-contraction step is silently inferred.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Probability of *avoiding* a fixed state in the first `t` post-initial
observations equals the corresponding explicit finite Markov-path mass. -/
theorem vvFiniteObservationPathLaw_avoid_first_eq_finite
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State)
    (t : Nat) (v : State) :
    vvFiniteObservationPathLaw P hP start
      {path : Nat → State | ∀ i : Fin t, path (i.val + 1) ≠ v} =
    ECRuntime.finiteTrajectoryMeasure P hP t start
      {history : ECRuntime.FiniteTrajectory State t |
        ∀ i : Fin t, history i ≠ v} := by
  let event : Set (ECRuntime.FiniteTrajectory State t) :=
    {history | ∀ i : Fin t, history i ≠ v}
  have hmeas : MeasurableSet event := by
    have hset : event =
        ⋂ i : Fin t, {history : ECRuntime.FiniteTrajectory State t |
          history i ≠ v} := by
      ext history
      simp only [event, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hset]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton v).compl.preimage
      (measurable_pi_apply i)
  have hpre :
      ECRuntime.transitionTrajectoryTail t ⁻¹' event =
        {path : Nat → State | ∀ i : Fin t, path (i.val + 1) ≠ v} := by
    ext path
    rfl
  rw [← hpre]
  exact vvFiniteObservationPathLaw_cylinder_eq_finite
    P hP start t event hmeas

end ECRuntimeMOCO
