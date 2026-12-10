import ECRuntimeMOCO.VVPointwiseAlmostSureCompletion

/-!
# M1 / Stage 606: a common random deadline for finite-front visits

Almost-sure visits of finitely many target vectors imply that almost every
observation trajectory has a finite (path-dependent) deadline by which *all*
of them have been visited. This is the finite-front stopping-time interface
between pointwise recurrence and VV archive completion. No independence of
hitting events, and no existence of the actual Markov observation path law,
is silently assumed.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- For a finite target set, eventual pointwise visitation on one path
admits a common finite deadline. -/
theorem finite_targets_common_visit_deadline
    {State : Type*} (target : Finset State) (path : Nat → State)
    (hvisit : ∀ v, v ∈ target → ∃ t : Nat, path t = v) :
    ∃ N : Nat, ∀ v, v ∈ target → ∃ t : Nat, t ≤ N ∧ path t = v := by
  classical
  have hbound : ∀ s : Finset State,
      (∀ v, v ∈ s → ∃ t : Nat, path t = v) →
      ∃ N : Nat, ∀ v, v ∈ s → ∃ t : Nat, t ≤ N ∧ path t = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨0, ?_⟩
        intro v hv
        simp at hv
    | @insert a s ha ih =>
        intro hs
        obtain ⟨t, ht⟩ := hs a (Finset.mem_insert_self a s)
        obtain ⟨N, hN⟩ := ih (by
          intro v hv
          exact hs v (Finset.mem_insert_of_mem hv))
        refine ⟨max t N, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨t, le_max_left _ _, ht⟩
        · obtain ⟨j, hj, heq⟩ := hN v hv
          exact ⟨j, hj.trans (le_max_right _ _), heq⟩
  exact hbound target hvisit

/-- Pointwise almost-sure recurrence of each member of a finite front
provides a common, almost-sure finite observation horizon. -/
theorem finite_targets_common_visit_deadline_ae
    {State : Type*} [MeasurableSpace State] (target : Finset State)
    (pathLaw : Measure (Nat → State))
    (hvisit : ∀ v, v ∈ target →
      ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = v) :
    ∀ᵐ path ∂pathLaw, ∃ N : Nat,
      ∀ v, v ∈ target → ∃ t : Nat, t ≤ N ∧ path t = v := by
  classical
  have hfinite : ∀ s : Finset State,
      (∀ v, v ∈ s → ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = v) →
      ∀ᵐ path ∂pathLaw, ∀ v, v ∈ s → ∃ t : Nat, path t = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        filter_upwards [] with path
        intro v hv
        simp at hv
    | @insert a s ha ih =>
        intro hs
        have hhead : ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = a :=
          hs a (Finset.mem_insert_self a s)
        have htail : ∀ᵐ path ∂pathLaw,
            ∀ v, v ∈ s → ∃ t : Nat, path t = v :=
          ih (by
            intro v hv
            exact hs v (Finset.mem_insert_of_mem hv))
        filter_upwards [hhead, htail] with path hp hq
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hp
        · exact hq v hv
  filter_upwards [hfinite target hvisit] with path hp
  exact finite_targets_common_visit_deadline target path hp

end ECRuntimeMOCO
