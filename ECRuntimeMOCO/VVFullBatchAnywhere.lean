import ECRuntimeMOCO.VVExactFront
import ECRuntimeMOCO.VVFiniteRuntimeSemantics

/-!
# M1 / Rudolph--Agapie (2000), Stage 561: observation-to-archive bridge

Any feasible observation history with a full-front batch, at *any* time,
produces the exact Pareto front, even if the archive initially contains
nonoptimal points. This combines the existing deterministic VV update
invariant with the finite-state first-hitting trajectory interpretation.
The missing stochastic obligation is to show that the chain produces such
full coverage almost surely, not to assume a full-front batch per step.
-/

namespace ECRuntimeMOCO

/-- A complete-front observation batch may occur after an arbitrary finite
prefix; subsequent feasible observations cannot undo the discovery. -/
theorem vvRun_eq_front_of_middle_full_batch
    (feasible front start batch : Finset (Nat × Nat))
    (before after : List (Finset (Nat × Nat)))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hbefore : ∀ b, b ∈ before → b ⊆ feasible)
    (hbatch : batch ⊆ feasible)
    (hafter : ∀ b, b ∈ after → b ⊆ feasible)
    (hfront : front ⊆ batch)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    vvRun start (before ++ batch :: after) = front := by
  apply vvRun_eq_front_of_separate_observations
    feasible front start (before ++ batch :: after) hstart hanti
  · intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · exact hbefore b hb
    · subst b
      exact hbatch
    · exact hafter b hb
  · exact hpareto
  · exact hmax
  · intro a ha
    right
    exact ⟨before, after, batch, rfl, hfront ha⟩

end ECRuntimeMOCO
