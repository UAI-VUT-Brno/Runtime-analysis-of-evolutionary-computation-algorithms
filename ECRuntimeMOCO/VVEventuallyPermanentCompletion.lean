import ECRuntimeMOCO.VVInfiniteObservationCompletion

/-!
# M1 / Rudolph--Agapie, Stage 581: permanent finite-front recovery

A single exact prefix is weaker than convergence of the archive process.
This proof constructs a common finite hitting horizon and proves that
*every later prefix* of a feasible observation path has the exact archive.
No path probability or Markov recurrence is assumed here.
-/

namespace ECRuntimeMOCO

/-- Once every front vector is eventually observed, every sufficiently
long finite prefix of the actual singleton-observation VV process has
exactly the Pareto front. This is stronger than the one-time Stage-571
existence statement. -/
theorem vvRun_eventually_always_exact_of_visits
    (feasible front start : Finset (Nat × Nat))
    (path : Nat → Nat × Nat)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ t, path t ∈ feasible)
    (hvisit : ∀ v, v ∈ front → ∃ t, path t = v)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    ∃ N : Nat, ∀ M : Nat, N ≤ M →
      vvRun start ((List.range (M + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  classical
  let hittingTime (v : {v : Nat × Nat // v ∈ front}) : Nat :=
    Classical.choose (hvisit v.1 v.2)
  let N : Nat := front.attach.sup hittingTime
  refine ⟨N, ?_⟩
  intro M hNM
  have harchive :
      vvRun start
        (((List.range (M + 1)).map path).map
          (fun v => ({v} : Finset (Nat × Nat)))) = front := by
    apply vvRun_singletons_eq_front_of_seen
      feasible front start ((List.range (M + 1)).map path)
      hstart hanti
    · intro v hv
      obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hv
      exact hfeasible i
    · intro v hv
      apply Finset.mem_union.mpr
      right
      have htime : hittingTime ⟨v, hv⟩ ≤ N :=
        Finset.le_sup (by simp)
      have hpath : path (hittingTime ⟨v, hv⟩) = v :=
        Classical.choose_spec (hvisit v hv)
      have hvlist : v ∈ (List.range (M + 1)).map path := by
        apply List.mem_map.mpr
        exact ⟨hittingTime ⟨v, hv⟩,
          List.mem_range.mpr (by omega), hpath⟩
      simpa using hvlist
    · exact hpareto
    · exact hmax
  simpa only [List.map_map, Function.comp_def] using harchive

end ECRuntimeMOCO
