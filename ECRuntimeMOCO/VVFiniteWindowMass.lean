import ECRuntimeMOCO.VVUniformFiniteAccess

/-!
# M1 / E2, Stage 531: finite-time window visitation mass

A finite irreducible chain provides positive mass at a state-dependent time.
Summing the genuine kernel powers over a common finite window converts this
into a *uniform lower bound on summed marginal visit masses*. The sum need
not be a probability (visits may overlap). It is not a bound on first-hit
events and must not be used as such until a path-space argument is supplied.
Periodicity is allowed: no common single-time transition bound is assumed.
-/

namespace ECRuntimeMOCO

/-- Uniformly positive sum of the marginal target masses in a finite time
window, obtained directly from Mathlib's irreducible Markov kernel. -/
theorem finiteIrreducibleKernel_uniform_window_mass
    {State : Type*} [Fintype State] [MeasurableSpace State]
    (kappa : ProbabilityTheory.Kernel State State)
    (reference : MeasureTheory.Measure State)
    (target : Set State) (htarget : MeasurableSet target)
    (hpositive : 0 < reference target)
    [ProbabilityTheory.Kernel.IsIrreducible reference kappa] :
    ∃ N : Nat, ∃ delta : ENNReal, 0 < delta ∧
      ∀ x : State, delta ≤
        (∑ k ∈ Finset.range (N + 1), (kappa ^ k) x target) := by
  classical
  obtain ⟨N, delta, hdelta, haccess⟩ :=
    finiteIrreducibleKernel_uniform_variable_time_access
      kappa reference target htarget hpositive
  refine ⟨N, delta, hdelta, ?_⟩
  intro x
  obtain ⟨k, hk, hmass⟩ := haccess x
  calc
    delta ≤ (kappa ^ k) x target := hmass
    _ ≤ ∑ j ∈ Finset.range (N + 1), (kappa ^ j) x target := by
      apply Finset.single_le_sum
        (s := Finset.range (N + 1))
        (f := fun j : Nat => (kappa ^ j) x target)
      · intro j _; exact bot_le
      · exact Finset.mem_range.mpr (by omega)

end ECRuntimeMOCO
