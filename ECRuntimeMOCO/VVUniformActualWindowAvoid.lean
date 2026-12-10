import ECRuntimeMOCO.VVUniformActualWindowHit

/-!
# M1 / Stage 661: actual finite-window avoidance from uniform hitting

An explicit uniform positive finite-trajectory hit mass implies a uniform
one-block *avoidance probability* bound under the genuine Markov path law.
This is the quantitative input for future block restart/strong-Markov
arguments, not a claim that independent blocks have been constructed.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A uniform positive hitting mass on every finite Markov observation
window bounds the complementary nonvisit event from every initial state.
No aperiodicity or independence assumption is introduced. -/
theorem vvFiniteObservationPathLaw_uniform_front_avoid
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (front : Finset State) (t : Nat)
    (hfinite : forall (start v : State), v ∈ front ->
      0 < ECRuntime.finiteTrajectoryMeasure P hP t start
        {history : ECRuntime.FiniteTrajectory State t |
          exists i : Fin t, history i = v}) :
    exists delta : ENNReal, 0 < delta ∧
      forall (start v : State), v ∈ front ->
        vvFiniteObservationPathLaw P hP start
          {path : Nat → State | forall i : Fin t, path (i.val + 1) ≠ v} ≤
            1 - delta := by
  classical
  obtain ⟨delta, hdelta, hhit⟩ :=
    vvFiniteObservationPathLaw_uniform_front_hit P hP front t hfinite
  refine ⟨delta, hdelta, ?_⟩
  intro start v hv
  letI : IsProbabilityMeasure (vvFiniteObservationPathLaw P hP start) :=
    vvFiniteObservationPathLaw_probability P hP start
  let avoid : Set (Nat → State) :=
    {path | forall i : Fin t, path (i.val + 1) ≠ v}
  have hmeas : MeasurableSet avoid := by
    have heq : avoid =
        ⋂ i : Fin t, {path : Nat → State | path (i.val + 1) ≠ v} := by
      ext path
      simp only [avoid, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_singleton v).compl.preimage
      (measurable_pi_apply (i.val + 1))
  have hcompl : avoidᶜ =
      {path : Nat → State | exists i : Fin t, path (i.val + 1) = v} := by
    ext path
    constructor
    · intro hnot
      by_contra hnone
      apply hnot
      intro i hi
      exact hnone ⟨i, hi⟩
    · rintro ⟨i, hi⟩ havoid
      exact (havoid i) hi
  have hbound := hhit start v hv
  rw [← hcompl] at hbound
  have hback :
      vvFiniteObservationPathLaw P hP start avoid ≤ 1 - delta := by
    calc
      vvFiniteObservationPathLaw P hP start avoid =
          1 - vvFiniteObservationPathLaw P hP start avoidᶜ := by
            have hback :
                vvFiniteObservationPathLaw P hP start (avoidᶜ)ᶜ =
                  1 - vvFiniteObservationPathLaw P hP start avoidᶜ :=
              prob_compl_eq_one_sub hmeas.compl
            simpa only [compl_compl] using hback
      _ ≤ 1 - delta := tsub_le_tsub_left hbound 1
  exact hback

end ECRuntimeMOCO
