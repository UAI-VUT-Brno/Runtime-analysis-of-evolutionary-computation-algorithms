import ECRuntimeMOCO.VVFrontDiscovery

/-!
# M1: finite observation coverage implies complete VV front discovery

This is the deterministic last step before importing a *genuine* recurrence
result for the underlying irreducible finite observation chain of Rudolph--
Agapie (2000). Front members may appear in different generations; no single
batch needs to contain the full front. Almost-sure visitation remains open.
-/

namespace ECRuntimeMOCO

/-- If every globally Pareto-optimal objective vector has been observed either
initially or in some generation, a repeated VV archive contains the entire
front. Different front vectors may be discovered in different generations.
The decomposition of a generation's observation sequence is explicit so no
unstated stochastic visitation assumption is hidden in this result. -/
theorem vvRun_covers_front_of_separate_observations
    (feasible front start : Finset (Nat × Nat))
    (generations : List (Finset (Nat × Nat)))
    (hstart : start ⊆ feasible)
    (hgen : ∀ batch, batch ∈ generations → batch ⊆ feasible)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hseen : ∀ a, a ∈ front →
      a ∈ start ∨ ∃ (before after : List (Finset (Nat × Nat)))
        (batch : Finset (Nat × Nat)),
        generations = before ++ batch :: after ∧ a ∈ batch) :
    vvCoversFront front (vvRun start generations) := by
  intro a ha
  rcases hseen a ha with hinit | ⟨before, after, batch, hsplit, hmem⟩
  · exact vvRun_retains_globalPareto feasible a generations hgen
      start hstart hinit (hpareto a ha)
  · subst generations
    have hbefore : ∀ b, b ∈ before → b ⊆ feasible := by
      intro b hb
      exact hgen b (by simp [hb])
    have hafter : ∀ b, b ∈ after → b ⊆ feasible := by
      intro b hb
      exact hgen b (by simp [hb])
    have hbatch : batch ⊆ feasible := hgen batch (by simp)
    exact vvRun_retains_globalPareto_discovered_in_batch
      feasible a start before after batch hstart hbefore hbatch
      hafter hmem (hpareto a ha)

end ECRuntimeMOCO
