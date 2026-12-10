import ECRuntimeMOCO.VVFullBatchAnywhere

/-!
# M1 / Rudolph--Agapie, Stage 566: individual observation trajectories

Specialize the archive's exact-front theorem to observations of ONE feasible
objective vector per evaluation. This removes the artificial assumption of a
single simultaneous full-front batch. The missing probabilistic step is
almost-sure visitation under the source's irreducible observation chain.
-/

namespace ECRuntimeMOCO

private theorem split_list_at_member {α : Type*} (xs : List α) (a : α)
    (ha : a ∈ xs) : ∃ pre post : List α, xs = pre ++ a :: post := by
  induction xs with
  | nil => simp at ha
  | cons head tail ih =>
    rcases List.mem_cons.mp ha with heq | htail
    · subst a
      exact ⟨[], tail, by simp⟩
    · obtain ⟨pre, post, hsplit⟩ := ih htail
      refine ⟨head :: pre, post, ?_⟩
      simp [hsplit]

/-- Every front vector may be discovered at a different evaluation time.
An exact complete archive is obtained from singleton batches once all front
values have appeared somewhere, regardless of their order. -/
theorem vvRun_singletons_eq_front_of_seen
    (feasible front start : Finset (Nat × Nat))
    (observations : List (Nat × Nat))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hobserved : ∀ v, v ∈ observations → v ∈ feasible)
    (hseen : front ⊆ start ∪ observations.toFinset)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    vvRun start (observations.map (fun v => ({v} : Finset (Nat × Nat)))) =
      front := by
  classical
  apply vvRun_eq_front_of_separate_observations
    feasible front start
    (observations.map (fun v => ({v} : Finset (Nat × Nat))))
    hstart hanti
  · intro batch hbatch
    obtain ⟨v, hv, h_eq⟩ := List.mem_map.mp hbatch
    subst batch
    simpa using (hobserved v hv)
  · exact hpareto
  · exact hmax
  · intro a ha
    rcases Finset.mem_union.mp (hseen ha) with hinit | hobs
    · exact Or.inl hinit
    · right
      have hmem : a ∈ observations := by simpa using hobs
      obtain ⟨pre, post, hsplit⟩ := split_list_at_member observations a hmem
      refine ⟨pre.map (fun v => ({v} : Finset (Nat × Nat))),
        post.map (fun v => ({v} : Finset (Nat × Nat))),
        ({a} : Finset (Nat × Nat)), ?_, by simp⟩
      simp [hsplit]

end ECRuntimeMOCO
