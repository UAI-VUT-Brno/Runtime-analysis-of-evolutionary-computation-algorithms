import ECRuntimeMOCO.VVExactFront

/-!
# M1, Stage 496: finite full-front observation certificate

A finite population's true Pareto set may be observed over several
iterations.  `vvRun_eq_front_of_separate_observations` already supplies this
result under a precise discovery predicate.  Here a single fully observed
batch is shown to discharge that predicate, independently of any stochastic
sampling assumption.  The irreducible-chain recurrence step in Rudolph and
Agapie (2000) remains open.
-/

namespace ECRuntimeMOCO

/-- If a feasible batch contains every globally optimal objective vector,
all later feasible VV updates retain exactly the Pareto front.  The
maximal-dominator assumption specifies the complete front; it is not hidden
in the use of the phrase 'Pareto front'. -/
theorem vvRun_eq_front_of_full_batch
    (feasible front start batch : Finset (Nat × Nat))
    (remaining : List (Finset (Nat × Nat)))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hbatch : batch ⊆ feasible)
    (hrest : ∀ b, b ∈ remaining → b ⊆ feasible)
    (hfront : front ⊆ batch)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    vvRun start (batch :: remaining) = front := by
  apply vvRun_eq_front_of_separate_observations
    feasible front start (batch :: remaining) hstart hanti
  · intro b hb
    rcases List.mem_cons.mp hb with hsame | htail
    · subst b
      exact hbatch
    · exact hrest b htail
  · exact hpareto
  · exact hmax
  · intro a ha
    right
    refine ⟨[], remaining, batch, ?_, hfront ha⟩
    simp

end ECRuntimeMOCO
