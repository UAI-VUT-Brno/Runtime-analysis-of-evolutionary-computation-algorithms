import ECRuntimeMOCO.VVFiniteIrreducibleAccess

/-!
# M1, Stage 506: uniform positive *variable-time* access on finite chains

Irreducibility gives a possibly different positive-probability access time
for each starting state. Finiteness yields both a common upper bound on the
length and a strictly positive common lower bound on the access mass. We do
not equate the different access times, assume aperiodicity, or yet assert a
uniform one-block hitting probability for trajectories. These distinctions
are essential for a faithful Rudolph--Agapie convergence proof.
-/

namespace ECRuntimeMOCO

/-- Every finite collection of positive `ENNReal` masses has a common
strictly positive lower bound, including the empty-index case. -/
theorem finite_positive_mass_uniform_lower
    {State : Type*} [Fintype State]
    (mass : State → ENNReal) (hpositive : ∀ x, 0 < mass x) :
    ∃ δ : ENNReal, 0 < δ ∧ ∀ x, δ ≤ mass x := by
  classical
  have aux : ∀ s : Finset State,
      ∃ δ : ENNReal, 0 < δ ∧ ∀ x ∈ s, δ ≤ mass x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨1, by norm_num, ?_⟩
        intro x hx
        simp at hx
    | @insert a s ha ih =>
        obtain ⟨δ, hδ, hbound⟩ := ih
        refine ⟨min δ (mass a), lt_min hδ (hpositive a), ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact min_le_right _ _
        · exact le_trans (min_le_left _ _) (hbound x hx)
  obtain ⟨δ, hδ, hbound⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun x => hbound x (Finset.mem_univ x)⟩

/-- A finite irreducible kernel has a uniformly positive *some-time* access
mass for every initial state, with the time bounded independently of the
state. This is not yet an equal-time bound (periodicity can prevent that). -/
theorem finiteIrreducibleKernel_uniform_variable_time_access
    {State : Type*} [Fintype State] [MeasurableSpace State]
    (κ : ProbabilityTheory.Kernel State State)
    (φ : MeasureTheory.Measure State)
    (target : Set State) (htarget : MeasurableSet target)
    (hpositive : 0 < φ target)
    [hIrred : ProbabilityTheory.Kernel.IsIrreducible φ κ] :
    ∃ N : Nat, ∃ δ : ENNReal, 0 < δ ∧
      ∀ x : State, ∃ k : Nat,
        k ≤ N ∧ δ ≤ (κ ^ k) x target := by
  classical
  obtain ⟨N, hN⟩ := finiteIrreducibleKernel_bounded_access
    κ φ target htarget hpositive
  let chosen : State → Nat := fun x => Classical.choose (hN x)
  have hchosen (x : State) :
      chosen x ≤ N ∧ 0 < (κ ^ chosen x) x target :=
    Classical.choose_spec (hN x)
  obtain ⟨δ, hδ, hbound⟩ :=
    finite_positive_mass_uniform_lower
      (fun x : State => (κ ^ chosen x) x target)
      (fun x => (hchosen x).2)
  exact ⟨N, δ, hδ, fun x => ⟨chosen x, (hchosen x).1, hbound x⟩⟩

/-- The preceding uniform variable-time access conclusion also applies
to the normalized, measurable target-kernel wrapper used in C1. -/
theorem MarkovTargetKernel.finite_irreducible_uniform_access
    {State : Type*} [Fintype State] [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (φ : MeasureTheory.Measure State)
    (hpositive : 0 < φ model.target)
    [ProbabilityTheory.Kernel.IsIrreducible φ model.kernel] :
    ∃ N : Nat, ∃ δ : ENNReal, 0 < δ ∧
      ∀ x : State, ∃ k : Nat,
        k ≤ N ∧ δ ≤ (model.kernel ^ k) x model.target := by
  exact finiteIrreducibleKernel_uniform_variable_time_access
    model.kernel φ model.target model.target_measurable hpositive

end ECRuntimeMOCO
