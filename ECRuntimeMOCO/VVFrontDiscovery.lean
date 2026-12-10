import ECRuntimeMOCO.VVFiniteRun

/-!
# M1: individual Pareto-front discovery over separated observation batches

The finite VV archive must retain *each* globally nondominated objective
vector once it is evaluated, even if other front members appear in later
batches. This deterministic statement is the interface to the paper's
irreducible finite-chain visitation argument, which is not yet proved.
-/

namespace ECRuntimeMOCO

/-- Consecutive VV updates compose over concatenated batch sequences. -/
theorem vvRun_append (start : Finset (Nat × Nat))
    (before after : List (Finset (Nat × Nat))) :
    vvRun start (before ++ after) = vvRun (vvRun start before) after := by
  induction before generalizing start with
  | nil => rfl
  | cons batch rest ih =>
      change vvRun (vvGeneration start batch) (rest ++ after) =
        vvRun (vvRun (vvGeneration start batch) rest) after
      exact ih (vvGeneration start batch)

/-- An already observed globally Pareto-optimal objective vector survives
any finite number of feasible VV generations. -/
theorem vvRun_retains_globalPareto
    (feasible : Finset (Nat × Nat)) (a : Nat × Nat)
    (generations : List (Finset (Nat × Nat)))
    (hgen : ∀ batch, batch ∈ generations → batch ⊆ feasible)
    (start : Finset (Nat × Nat)) (hstart : start ⊆ feasible)
    (ha : a ∈ start)
    (hpareto : ∀ b, b ∈ feasible → ¬ strictDominates b a) :
    a ∈ vvRun start generations := by
  have hcover : vvCoversFront ({a} : Finset (Nat × Nat)) start := by
    intro z hz
    have hza : z = a := Finset.mem_singleton.mp hz
    simpa [hza] using ha
  have hfront : ∀ z, z ∈ ({a} : Finset (Nat × Nat)) →
      ∀ b, b ∈ feasible → ¬ strictDominates b z := by
    intro z hz b hb
    have hza : z = a := Finset.mem_singleton.mp hz
    subst z
    exact hpareto b hb
  have hret := vvRun_preserves_globalFront feasible {a} hfront
    generations hgen start hstart hcover
  exact hret (by simp)

/-- A front point discovered in any particular batch remains present after
all subsequent feasible generations, regardless of earlier observations. -/
theorem vvRun_retains_globalPareto_discovered_in_batch
    (feasible : Finset (Nat × Nat)) (a : Nat × Nat)
    (start : Finset (Nat × Nat))
    (before after : List (Finset (Nat × Nat)))
    (batch : Finset (Nat × Nat))
    (hstart : start ⊆ feasible)
    (hbefore : ∀ b, b ∈ before → b ⊆ feasible)
    (hbatch : batch ⊆ feasible)
    (hafter : ∀ b, b ∈ after → b ⊆ feasible)
    (hseen : a ∈ batch)
    (hpareto : ∀ b, b ∈ feasible → ¬ strictDominates b a) :
    a ∈ vvRun start (before ++ batch :: after) := by
  have hprefix : vvRun start before ⊆ feasible :=
    vvRun_subset_feasible feasible before hbefore start hstart
  have hvalid : vvRun start before ∪ batch ⊆ feasible :=
    Finset.union_subset hprefix hbatch
  have hfirst : a ∈ vvGeneration (vvRun start before) batch := by
    apply vvGeneration_mem_of_undominated
    · exact Finset.mem_union_right _ hseen
    · intro b hb
      exact hpareto b (hvalid hb)
  have hnext : vvGeneration (vvRun start before) batch ⊆ feasible :=
    (vvGeneration_subset_union (vvRun start before) batch).trans hvalid
  rw [vvRun_append]
  change a ∈ vvRun (vvGeneration (vvRun start before) batch) after
  exact vvRun_retains_globalPareto feasible a after hafter
    (vvGeneration (vvRun start before) batch) hnext hfirst hpareto

end ECRuntimeMOCO
