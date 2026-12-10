import ECRuntimeMOCO.CauchyBatchSuccessProbability

/-!
# C2 / Zhang--Hu (2015), Stage 560: explicit batch survivor selection

The prior normalized product-Cauchy law yields a probability of generating
at least one target offspring. We now define an explicit *elitist target
retention* rule: keep a successful parent, otherwise retain a successful
batch offspring if available, otherwise retain the parent. This proves the
logical equality of a successful selected parent with the union of the
parent-success and batch-success events. Constructing a measurable Markov
kernel for this selector is the next (nontrivial) step. This target-centric
selection is a stated algorithmic variant, not a claim that the source
paper's complete survivor-selection rule has already been formalized.
-/

namespace ECRuntimeMOCO

/-- Deterministic event equivalence: some offspring hits the target exactly
when the batch is in the complement of the all-fail product event. -/
theorem cauchyBatchSomeHit_iff_exists {k d : Nat}
    (target : Set (RealPoint d)) (batch : Fin k → RealPoint d) :
    batch ∈ cauchyBatchSomeHit target ↔
      ∃ i : Fin k, batch i ∈ target := by
  classical
  simp [cauchyBatchSomeHit, Set.mem_pi]

/-- A target-elitist selection variant on a batch of offspring. The choice
of a successful offspring is noncomputable; its measurability is *not*
assumed or claimed by this definition. -/
noncomputable def cauchyTargetElitistSelect {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin k → RealPoint d) : RealPoint d := by
  classical
  exact if hp : parent ∈ target then parent
    else if hb : ∃ i : Fin k, batch i ∈ target
      then batch (Classical.choose hb) else parent

/-- The survivor remains successful whenever its parent is successful. -/
theorem cauchyTargetElitistSelect_parent_success {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin k → RealPoint d) (hp : parent ∈ target) :
    cauchyTargetElitistSelect parent target batch ∈ target := by
  unfold cauchyTargetElitistSelect
  simpa only [dif_pos hp] using hp

/-- A successful offspring is selected whenever the parent has not
already succeeded. -/
theorem cauchyTargetElitistSelect_batch_success {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin k → RealPoint d)
    (hbatch : ∃ i : Fin k, batch i ∈ target) :
    cauchyTargetElitistSelect parent target batch ∈ target := by
  classical
  by_cases hp : parent ∈ target
  · exact cauchyTargetElitistSelect_parent_success parent target batch hp
  · unfold cauchyTargetElitistSelect
    simpa only [dif_neg hp, dif_pos hbatch] using
      (Classical.choose_spec hbatch)

/-- The survivor hits the target if and only if the parent was already
successful or at least one generated offspring hits the target. -/
theorem cauchyTargetElitistSelect_success_iff {k d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin k → RealPoint d) :
    cauchyTargetElitistSelect parent target batch ∈ target ↔
      parent ∈ target ∨ batch ∈ cauchyBatchSomeHit target := by
  classical
  rw [cauchyBatchSomeHit_iff_exists]
  constructor
  · intro hselected
    by_cases hp : parent ∈ target
    · exact Or.inl hp
    · right
      by_contra hno
      have hsel : cauchyTargetElitistSelect parent target batch = parent := by
        unfold cauchyTargetElitistSelect
        simp only [dif_neg hp, dif_neg hno]
      exact hp (hsel ▸ hselected)
  · intro hor
    rcases hor with hp | hbatch
    · exact cauchyTargetElitistSelect_parent_success parent target batch hp
    · exact cauchyTargetElitistSelect_batch_success parent target batch hbatch

end ECRuntimeMOCO
