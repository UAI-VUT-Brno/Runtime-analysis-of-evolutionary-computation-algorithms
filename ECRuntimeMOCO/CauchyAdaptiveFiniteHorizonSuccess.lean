import ECRuntimeMOCO.CauchyAdaptiveBatchSurvival

/-!
# C2 / Stage 645: finite-horizon success for one adaptive path law

The common-path-law recurrence gives a quantitative *probability of some
successful selection by time t*. It is not a product of unrelated
one-generation marginal probabilities. The probability-law normalization
is made explicit, and the source EP transition must still establish the
conditional recurrence, rather than being replaced by the target-elitist
surrogate selector.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The cumulative count of adaptive offspring gives an explicit lower
bound on success by generation `t` under one probability trajectory law. -/
theorem cauchy_adaptive_path_success_by_horizon_ge
    (pathLaw : Measure (Nat → Bool)) (hprob : IsProbabilityMeasure pathLaw)
    (q : ENNReal) (batchSize : Nat → Nat)
    (hstart : pathLaw {path : Nat → Bool |
      ∀ s : Nat, s ≤ 0 → path s ≠ true} ≤ 1)
    (hstep : ∀ t : Nat,
      pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ t + 1 → path s ≠ true} ≤
      (1 - q) ^ batchSize t *
        pathLaw {path : Nat → Bool |
          ∀ s : Nat, s ≤ t → path s ≠ true})
    (t : Nat) :
    1 - (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i) ≤
      pathLaw {path : Nat → Bool |
        ∃ s : Nat, s ≤ t ∧ path s = true} := by
  classical
  letI : IsProbabilityMeasure pathLaw := hprob
  let avoid : Set (Nat → Bool) :=
    {path | ∀ s : Nat, s ≤ t → path s ≠ true}
  have hmeas : MeasurableSet avoid := by
    have hset : avoid =
        ⋂ s : Finset.Iic t, {path : Nat → Bool | path s.val ≠ true} := by
      ext path
      simp only [avoid, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hp s
        exact hp s.val (Finset.mem_Iic.mp s.property)
      · intro hp s hs
        exact hp ⟨s, Finset.mem_Iic.mpr hs⟩
    rw [hset]
    apply MeasurableSet.iInter
    intro s
    exact (measurableSet_singleton true).compl.preimage
      (measurable_pi_apply (s.val : Nat))
  have hcompl :
      {path : Nat → Bool | ∃ s : Nat, s ≤ t ∧ path s = true} = avoidᶜ := by
    ext path
    constructor
    · rintro ⟨s, hs, heq⟩ havoid
      exact (havoid s hs) heq
    · intro hnot
      by_contra hnone
      apply hnot
      intro s hs heq
      exact hnone ⟨s, hs, heq⟩
  have hbound : pathLaw avoid ≤
      (1 - q) ^ (∑ i ∈ Finset.range t, batchSize i) :=
    cauchy_adaptive_batches_survival_bound q batchSize
      (fun k => pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ k → path s ≠ true})
      hstart hstep t
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  exact tsub_le_tsub_left hbound 1

end ECRuntimeMOCO
