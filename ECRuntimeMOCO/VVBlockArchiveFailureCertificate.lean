import ECRuntimeMOCO.VVBlockFrontFailureTail
import ECRuntimeMOCO.VVFiniteFrontActualFailureBound

/-!
# M1 / Stage 636: block contraction implies quantitative VV archive recovery

The pointwise Markov block-survival recurrence is now connected directly to
failure of the *actual* finite-prefix VV archive to contain the full Pareto
front.  No independence among front-point visits is assumed.  Feasible
observations and the correct block recurrence must still be obtained from
the source observation chain; irreducibility alone has not silently been
replaced by an independent sampling hypothesis.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- For feasible observations, pointwise block contraction bounds the
probability of actual archive noncompletion after `t` blocks by the finite
front size times `q ^ t`.  Every hypothesis refers to a common path law. -/
theorem vvRun_block_failure_le_geometric
    (feasible front start : Finset (Nat × Nat))
    (pathLaw : Measure (Nat → Nat × Nat))
    (block : Nat) (q : ENNReal)
    (hprob : IsProbabilityMeasure pathLaw)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∃ s : Nat, s ≤ block * t ∧ path s ∉ feasible} = 0)
    (hstep : ∀ v, v ∈ front → ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
        q * pathLaw {path : Nat → Nat × Nat |
          ∀ s : Nat, s ≤ block * t → path s ≠ v})
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (t : Nat) :
    pathLaw {path : Nat → Nat × Nat |
      vvRun start ((List.range (block * t + 1)).map
        (fun s => ({path s} : Finset (Nat × Nat)))) ≠ front} ≤
      (front.card : ENNReal) * q ^ t := by
  classical
  letI : IsProbabilityMeasure pathLaw := hprob
  have hinit : ∀ v ∈ front,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤ 1 := by
    intro v _
    calc
      pathLaw _ ≤ pathLaw Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hsubset :
      {path : Nat → Nat × Nat |
        vvRun start ((List.range (block * t + 1)).map
          (fun s => ({path s} : Finset (Nat × Nat)))) ≠ front} ⊆
      {path : Nat → Nat × Nat |
        ∃ s : Nat, s ≤ block * t ∧ path s ∉ feasible} ∪
      {path : Nat → Nat × Nat |
        ∃ v, v ∈ front ∧
          ∀ s : Nat, s ≤ block * t → path s ≠ v} := by
    intro path hbad
    by_contra hnot
    have hfeas : ∀ s : Nat, s ≤ block * t → path s ∈ feasible := by
      intro s hs
      by_contra hn
      exact hnot (Or.inl ⟨s, hs, hn⟩)
    have hvisit : ∀ v, v ∈ front →
        ∃ s : Nat, s ≤ block * t ∧ path s = v := by
      intro v hv
      by_contra hn
      have hmiss : ∀ s : Nat, s ≤ block * t → path s ≠ v := by
        intro s hs heq
        exact hn ⟨s, hs, heq⟩
      exact hnot (Or.inr ⟨v, hv, hmiss⟩)
    exact hbad (vvRun_exact_of_bounded_visits
      feasible front start path (block * t) hstart hanti
      hfeas hvisit hpareto hmax)
  calc
    pathLaw {path : Nat → Nat × Nat |
        vvRun start ((List.range (block * t + 1)).map
          (fun s => ({path s} : Finset (Nat × Nat)))) ≠ front} ≤
      pathLaw ({path : Nat → Nat × Nat |
        ∃ s : Nat, s ≤ block * t ∧ path s ∉ feasible} ∪
        {path : Nat → Nat × Nat |
          ∃ v, v ∈ front ∧
            ∀ s : Nat, s ≤ block * t → path s ≠ v}) :=
      measure_mono hsubset
    _ ≤ pathLaw {path : Nat → Nat × Nat |
        ∃ s : Nat, s ≤ block * t ∧ path s ∉ feasible} +
      pathLaw {path : Nat → Nat × Nat |
        ∃ v, v ∈ front ∧
          ∀ s : Nat, s ≤ block * t → path s ≠ v} :=
      measure_union_le _ _
    _ ≤ (front.card : ENNReal) * q ^ t := by
      rw [hfeasible t, zero_add]
      exact vv_block_front_nonvisit_le
        front pathLaw block q hinit hstep t

end ECRuntimeMOCO
