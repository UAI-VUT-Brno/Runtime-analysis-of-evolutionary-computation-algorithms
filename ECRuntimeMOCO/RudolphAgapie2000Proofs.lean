import ECRuntimeMOCO.RudolphAgapie2000
import ECRuntimeMOCO.ArchiveInvariants

/-!
# M1 proof candidates: deterministic VV archive

These are finite-front invariants below Rudolph--Agapie Proposition 1. The
irreducibility/Markov recurrence and source-specific distance convergence
have **not** been established by these theorems.
-/

namespace ECRuntimeMOCO

/-- The initialized VV archive contains only actually observed vectors. -/
theorem vvInitialArchive_subset (observed : Finset (Nat × Nat)) :
    vvInitialArchive observed ⊆ observed := by
  exact nondominatedValues_subset observed

/-- VV initialization removes all strict domination relations. -/
theorem vvInitialArchive_antichain (observed : Finset (Nat × Nat)) :
    IsArchiveAntichain (vvInitialArchive observed) := by
  exact nondominatedValues_antichain observed

/-- Each VV generation is a Pareto antichain, irrespective of offspring law. -/
theorem vvGeneration_antichain (archive offspring : Finset (Nat × Nat)) :
    IsArchiveAntichain (vvGeneration archive offspring) := by
  exact nondominatedValues_antichain (archive ∪ offspring)

/-- A VV generation contains only values from the old archive or new evaluations. -/
theorem vvGeneration_subset_union (archive offspring : Finset (Nat × Nat)) :
    vvGeneration archive offspring ⊆ archive ∪ offspring := by
  exact nondominatedValues_subset (archive ∪ offspring)

/-- A globally nondominated observed value survives the VV update. -/
theorem vvGeneration_mem_of_undominated (archive offspring : Finset (Nat × Nat))
    (a : Nat × Nat) (ha : a ∈ archive ∪ offspring)
    (hglobal : ∀ b, b ∈ archive ∪ offspring → ¬ strictDominates b a) :
    a ∈ vvGeneration archive offspring := by
  exact (mem_nondominatedValues_iff (archive ∪ offspring) a).2 ⟨ha, hglobal⟩

/-- An empty observation yields an empty VV archive. -/
theorem vvInitialArchive_empty : vvInitialArchive ∅ = ∅ := by
  classical
  simp [vvInitialArchive, nondominatedValues]

/-- Coverage is preserved when a new archive includes the previous one. -/
theorem vvCoversFront_mono (front before after : Finset (Nat × Nat))
    (hcover : vvCoversFront front before) (hsub : before ⊆ after) :
    vvCoversFront front after := by
  intro a ha
  exact hsub (hcover ha)

/-- If all feasible values are drawn from a finite set, every globally
Pareto-optimal value observed in the current VV generation is retained.
This is the deterministic archive half of Proposition 1; stochastic
visitation by an irreducible chain is still a separate obligation. -/
theorem vvGeneration_covers_observed_globalFront
    (feasible front archive offspring : Finset (Nat × Nat))
    (hseen : front ⊆ archive ∪ offspring)
    (hvalid : archive ∪ offspring ⊆ feasible)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible → ¬ strictDominates b a) :
    vvCoversFront front (vvGeneration archive offspring) := by
  intro a ha
  apply vvGeneration_mem_of_undominated archive offspring a (hseen ha)
  intro b hb
  exact hpareto a ha b (hvalid hb)

/-- Once a feasible, globally Pareto-optimal value is archived, subsequent
VV generations cannot discard it while offspring remain feasible. -/
theorem vvGeneration_preserves_globalFront
    (feasible front archive offspring : Finset (Nat × Nat))
    (hcover : vvCoversFront front archive)
    (hvalid : archive ∪ offspring ⊆ feasible)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible → ¬ strictDominates b a) :
    vvCoversFront front (vvGeneration archive offspring) := by
  apply vvGeneration_covers_observed_globalFront
    feasible front archive offspring
  · exact Finset.Subset.trans hcover Finset.subset_union_left
  · exact hvalid
  · exact hpareto

end ECRuntimeMOCO
