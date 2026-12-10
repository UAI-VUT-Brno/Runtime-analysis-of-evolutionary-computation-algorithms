import ECRuntimeMOCO.VVFiniteFrontCompletion

/-!
# M1, Stage 491: exact VV front equality after complete observation

The previous stage guarantees that all globally Pareto-optimal objective
vectors are retained. An antichain cannot also contain a strictly dominated
vector when one of its dominators is present. This yields *equality*, not just
front coverage, given an explicit domination witness for every nonfront
feasible vector. It does not assert that any stochastic process supplies the
required observations; that is the remaining irreducible-chain obligation.
-/

namespace ECRuntimeMOCO

/-- The finite VV archive equals the full Pareto front once every front point
has been observed (possibly in separate batches), provided the front contains
a strict dominator for every feasible nonfront objective vector. -/
theorem vvRun_eq_front_of_separate_observations
    (feasible front start : Finset (Nat × Nat))
    (generations : List (Finset (Nat × Nat)))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hgen : ∀ batch, batch ∈ generations → batch ⊆ feasible)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (hseen : ∀ a, a ∈ front →
      a ∈ start ∨ ∃ (before after : List (Finset (Nat × Nat)))
        (batch : Finset (Nat × Nat)),
        generations = before ++ batch :: after ∧ a ∈ batch) :
    vvRun start generations = front := by
  classical
  have hcover : front ⊆ vvRun start generations :=
    vvRun_covers_front_of_separate_observations
      feasible front start generations hstart hgen hpareto hseen
  have hvalid : vvRun start generations ⊆ feasible :=
    vvRun_subset_feasible feasible generations hgen start hstart
  have harch : IsArchiveAntichain (vvRun start generations) :=
    vvRun_antichain generations start hanti
  apply Finset.Subset.antisymm ?_ hcover
  intro a ha
  by_contra hnot
  obtain ⟨b, hb, hdom⟩ := hmax a (hvalid ha) hnot
  exact (harch a ha b (hcover hb)) hdom

end ECRuntimeMOCO
