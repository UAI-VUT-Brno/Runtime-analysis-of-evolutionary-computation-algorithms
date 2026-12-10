import ECRuntimeMOCO.VVSingletonObservationHistory

/-!
# M1 / Rudolph--Agapie, Stage 571: eventual visits yield finite-time exact archives

No common simultaneous front batch is needed.  On an *individual infinite
observation trajectory*, finite Pareto coverage and eventual visitation of
each Pareto vector imply that there is ONE finite prefix after which the VV
archive is exactly the front.  This is deterministic pathwise convergence;
proving that the Mathlib irreducible observation law gives these paths
probability one remains an independent probabilistic obligation.
-/

namespace ECRuntimeMOCO

/-- If every Pareto value is visited somewhere on an infinite observation
path, a finite initial segment already suffices for exact archive recovery.
The common horizon is obtained by taking the finite supremum of individual
hitting times.  This uses `Finset.attach.sup`, without assuming visits occur
in the same generation or that the chain is aperiodic. -/
theorem vvRun_finite_prefix_eq_front_of_eventual_visits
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
    ∃ N : Nat,
      vvRun start
        ((List.range (N + 1)).map
          (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  classical
  let horizon (v : {v : Nat × Nat // v ∈ front}) : Nat :=
    Classical.choose (hvisit v.1 v.2)
  let N : Nat := front.attach.sup horizon
  refine ⟨N, ?_⟩
  -- The history is first mapped to observations and then to singleton
  -- batches. Normalize the two maps only after applying the archive lemma.
  have harchive :
      vvRun start
        (((List.range (N + 1)).map path).map
          (fun v => ({v} : Finset (Nat × Nat)))) = front := by
    apply vvRun_singletons_eq_front_of_seen
      feasible front start ((List.range (N + 1)).map path)
      hstart hanti
    · intro v hv
      obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hv
      exact hfeasible i
    · intro v hv
      apply Finset.mem_union.mpr
      right
      have hvtime : horizon ⟨v, hv⟩ ≤ N := by
        exact Finset.le_sup (by simp)
      have hvpath : path (horizon ⟨v, hv⟩) = v :=
        Classical.choose_spec (hvisit v hv)
      have hvlist : v ∈ (List.range (N + 1)).map path := by
        apply List.mem_map.mpr
        exact ⟨horizon ⟨v, hv⟩,
          List.mem_range.mpr (by omega), hvpath⟩
      simpa using hvlist
    · exact hpareto
    · exact hmax
  simpa only [List.map_map, Function.comp_def] using harchive

end ECRuntimeMOCO
