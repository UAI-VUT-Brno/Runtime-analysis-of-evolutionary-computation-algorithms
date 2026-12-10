import ECRuntimeMOCO.VVFiniteWindowAvoidLaw

/-!
# M1 / Stage 651: exact finite-window hitting law of the observation chain

The finite Markov trajectory law of Stage 646 now identifies the complementary
*visit* event, rather than just the avoidance event. The probability is
computed on the true path law and equals an explicit finite-path probability;
no independent-observation approximation is introduced. Translating the
finite-path masses into uniform block restart bounds is the next obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- For any finite window, visiting `v` at least once in the first `t`
post-initial observations has its exact finite Markov-chain path mass. -/
theorem vvFiniteObservationPathLaw_hit_first_eq_finite
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State)
    (t : Nat) (v : State) :
    vvFiniteObservationPathLaw P hP start
      {path : Nat → State | ∃ i : Fin t, path (i.val + 1) = v} =
    ECRuntime.finiteTrajectoryMeasure P hP t start
      {history : ECRuntime.FiniteTrajectory State t |
        ∃ i : Fin t, history i = v} := by
  classical
  letI : IsProbabilityMeasure (vvFiniteObservationPathLaw P hP start) :=
    vvFiniteObservationPathLaw_probability P hP start
  let pathAvoid : Set (Nat → State) :=
    {path | ∀ i : Fin t, path (i.val + 1) ≠ v}
  let finiteAvoid : Set (ECRuntime.FiniteTrajectory State t) :=
    {history | ∀ i : Fin t, history i ≠ v}
  have hpathMeas : MeasurableSet pathAvoid := by
    have heq : pathAvoid =
        ⋂ i : Fin t, {path : Nat → State | path (i.val + 1) ≠ v} := by
      ext path
      simp only [pathAvoid, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton v).compl.preimage
      (measurable_pi_apply (i.val + 1))
  have hfiniteMeas : MeasurableSet finiteAvoid := by
    have heq : finiteAvoid =
        ⋂ i : Fin t, {history : ECRuntime.FiniteTrajectory State t |
          history i ≠ v} := by
      ext history
      simp only [finiteAvoid, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton v).compl.preimage
      (measurable_pi_apply i)
  have hpathCompl :
      {path : Nat → State | ∃ i : Fin t, path (i.val + 1) = v} =
        pathAvoidᶜ := by
    ext path
    constructor
    · rintro ⟨i, hi⟩ havoid
      exact (havoid i) hi
    · intro hnot
      by_contra hnone
      apply hnot
      intro i hi
      exact hnone ⟨i, hi⟩
  have hfiniteCompl :
      {history : ECRuntime.FiniteTrajectory State t |
        ∃ i : Fin t, history i = v} = finiteAvoidᶜ := by
    ext history
    constructor
    · rintro ⟨i, hi⟩ havoid
      exact (havoid i) hi
    · intro hnot
      by_contra hnone
      apply hnot
      intro i hi
      exact hnone ⟨i, hi⟩
  calc
    vvFiniteObservationPathLaw P hP start
        {path : Nat → State | ∃ i : Fin t, path (i.val + 1) = v} =
      1 - vvFiniteObservationPathLaw P hP start pathAvoid := by
        rw [hpathCompl, prob_compl_eq_one_sub hpathMeas]
    _ = 1 - ECRuntime.finiteTrajectoryMeasure P hP t start finiteAvoid := by
      rw [show vvFiniteObservationPathLaw P hP start pathAvoid =
          ECRuntime.finiteTrajectoryMeasure P hP t start finiteAvoid from
        vvFiniteObservationPathLaw_avoid_first_eq_finite P hP start t v]
    _ = ECRuntime.finiteTrajectoryMeasure P hP t start
        {history : ECRuntime.FiniteTrajectory State t |
          ∃ i : Fin t, history i = v} := by
      rw [hfiniteCompl, prob_compl_eq_one_sub hfiniteMeas]

/-- An explicit finite-path hitting lower bound transfers unchanged to
actual finite-time observations. It can be instantiated by a future
irreducibility/finite-window mass calculation. -/
theorem vvFiniteObservationPathLaw_hit_first_ge
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State)
    (t : Nat) (v : State) (delta : ENNReal)
    (hfinite : delta ≤ ECRuntime.finiteTrajectoryMeasure P hP t start
      {history : ECRuntime.FiniteTrajectory State t |
        ∃ i : Fin t, history i = v}) :
    delta ≤ vvFiniteObservationPathLaw P hP start
      {path : Nat → State | ∃ i : Fin t, path (i.val + 1) = v} := by
  rw [vvFiniteObservationPathLaw_hit_first_eq_finite]
  exact hfinite

end ECRuntimeMOCO
