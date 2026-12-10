import ECRuntimeMOCO.VVFiniteBlockVisit

/-!
# M1 / Rudolph--Agapie (2000), Stage 541: positive genuine block-hit probability

Irreducibility gives a uniform positive *sum* of marginal visit masses.
The Stage 536 path-event union argument transfers this to a genuine hit event.
Here we remove the multiplicative window factor to obtain strict positivity
for every starting state, without asserting an equal-time transition bound.

The stochastic path-law marginal identity remains a hypothesis. The next
mathematical step is to instantiate it with the finite-chain trajectory
constructed by Mathlib and iterate block nonvisitation using conditional laws.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- An irreducible finite kernel visits a positive-measure target with
strictly positive probability in a common finite window, for any path law
whose one-time marginals are the correct powers of the kernel. -/
theorem finiteIrreducibleKernel_window_hit_pos
    {State Path : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSpace Path]
    (κ : ProbabilityTheory.Kernel State State)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [ProbabilityTheory.Kernel.IsIrreducible reference κ]
    (pathLaw : State → Measure Path) (atTime : Path → Nat → State)
    (hmarginal : ∀ (x : State) (k : Nat),
      pathLaw x {ω | atTime ω k ∈ target} = (κ ^ k) x target) :
    ∃ N : Nat, ∀ x : State,
      0 < pathLaw x (VisitsWithin atTime target N) := by
  obtain ⟨N, δ, hδ, hwindow⟩ :=
    finiteIrreducibleKernel_window_hit_mass
      κ reference target htarget hpositive pathLaw atTime hmarginal
  refine ⟨N, ?_⟩
  intro x
  have hmass : 0 < ((N + 1 : Nat) : ENNReal) *
      pathLaw x (VisitsWithin atTime target N) :=
    lt_of_lt_of_le hδ (hwindow x)
  by_contra hnot
  have hz : pathLaw x (VisitsWithin atTime target N) = 0 :=
    le_antisymm (le_of_not_gt hnot) bot_le
  simp [hz] at hmass

end ECRuntimeMOCO
