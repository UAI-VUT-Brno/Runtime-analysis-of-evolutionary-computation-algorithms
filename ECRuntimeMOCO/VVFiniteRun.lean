import ECRuntimeMOCO.RudolphAgapie2000Proofs

/-!
# M1: deterministic many-generation VV archive certificates

The first paper-level probability obligation (finite irreducible Markov-chain
recurrence) is deliberately separate.  These lemmas show that *once* enough
feasible objective values have been observed, the algorithm's actual repeated
VV archive updates retain the finite Pareto front forever.  No unproved
assumption about independence of generations or one-step full support is used.
-/

namespace ECRuntimeMOCO

/-- Consecutive VV archive updates, with externally supplied evaluated
objective-vector batches. -/
noncomputable def vvRun (start : Finset (Nat × Nat)) :
    List (Finset (Nat × Nat)) → Finset (Nat × Nat)
  | [] => start
  | offspring :: rest => vvRun (vvGeneration start offspring) rest

/-- Repeated VV updates retain the antichain property. -/
theorem vvRun_antichain (generations : List (Finset (Nat × Nat))) :
    ∀ start : Finset (Nat × Nat), IsArchiveAntichain start →
      IsArchiveAntichain (vvRun start generations) := by
  induction generations with
  | nil =>
      intro start hstart
      simpa [vvRun] using hstart
  | cons offspring rest ih =>
      intro start _hstart
      simpa [vvRun] using ih (vvGeneration start offspring)
        (vvGeneration_antichain start offspring)

/-- Every repeatedly updated VV archive contains only feasible vectors,
provided the initial archive and every observed batch are feasible. -/
theorem vvRun_subset_feasible (feasible : Finset (Nat × Nat)) :
    ∀ generations : List (Finset (Nat × Nat)),
      (∀ offspring, offspring ∈ generations → offspring ⊆ feasible) →
      ∀ start : Finset (Nat × Nat), start ⊆ feasible →
        vvRun start generations ⊆ feasible := by
  intro generations
  induction generations with
  | nil =>
      intro _hgen start hstart
      simpa [vvRun] using hstart
  | cons offspring rest ih =>
      intro hgen start hstart
      have ho : offspring ⊆ feasible := hgen offspring (by simp)
      have hr : ∀ generation, generation ∈ rest → generation ⊆ feasible := by
        intro generation hmem
        exact hgen generation (by simp [hmem])
      have hnext : vvGeneration start offspring ⊆ feasible :=
        (vvGeneration_subset_union start offspring).trans
          (Finset.union_subset hstart ho)
      simpa [vvRun] using ih hr (vvGeneration start offspring) hnext

/-- Deterministic finite-horizon front preservation.  This is the archive
half of Rudolph--Agapie's Proposition 1, not the irreducible-chain theorem. -/
theorem vvRun_preserves_globalFront
    (feasible front : Finset (Nat × Nat))
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a) :
    ∀ generations : List (Finset (Nat × Nat)),
      (∀ offspring, offspring ∈ generations → offspring ⊆ feasible) →
      ∀ start : Finset (Nat × Nat), start ⊆ feasible →
        vvCoversFront front start →
        vvCoversFront front (vvRun start generations) := by
  intro generations
  induction generations with
  | nil =>
      intro _hgen start _hstart hcover
      simpa [vvRun] using hcover
  | cons offspring rest ih =>
      intro hgen start hstart hcover
      have ho : offspring ⊆ feasible := hgen offspring (by simp)
      have hr : ∀ generation, generation ∈ rest → generation ⊆ feasible := by
        intro generation hmem
        exact hgen generation (by simp [hmem])
      have hvalid : start ∪ offspring ⊆ feasible :=
        Finset.union_subset hstart ho
      have hnext : vvGeneration start offspring ⊆ feasible :=
        (vvGeneration_subset_union start offspring).trans hvalid
      have hcovered := vvGeneration_preserves_globalFront
        feasible front start offspring hcover hvalid hpareto
      simpa [vvRun] using ih hr (vvGeneration start offspring) hnext hcovered

/-- A single batch exposing the complete global front guarantees coverage
at every subsequent iteration, for arbitrary feasible future batches. -/
theorem vvRun_covers_after_full_observation
    (feasible front start observed : Finset (Nat × Nat))
    (later : List (Finset (Nat × Nat)))
    (hseen : front ⊆ start ∪ observed)
    (hvalid : start ∪ observed ⊆ feasible)
    (hlater : ∀ offspring, offspring ∈ later → offspring ⊆ feasible)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a) :
    vvCoversFront front (vvRun (vvGeneration start observed) later) := by
  apply vvRun_preserves_globalFront feasible front hpareto later hlater
    (vvGeneration start observed)
    ((vvGeneration_subset_union start observed).trans hvalid)
  exact vvGeneration_covers_observed_globalFront
    feasible front start observed hseen hvalid hpareto

end ECRuntimeMOCO
