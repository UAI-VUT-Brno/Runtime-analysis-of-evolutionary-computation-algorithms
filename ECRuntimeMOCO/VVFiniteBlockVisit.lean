import ECRuntimeMOCO.VVFiniteWindowMass

/-!
# M1 / E2, Stage 536: finite-window first-visit event bound

A sum of marginal target-visit probabilities is NOT itself a hitting
probability. Here the actual path event (visiting at least once in a finite
window) is introduced. A finite union bound in the reverse direction converts
the verified sum-of-marginals minorant into a block first-visit minorant,
*provided the path law has the specified Markov-kernel marginals*.
This remains valid for periodic irreducible chains. Constructing the canonical
path law, and then iterating this block bound conditionally, remain open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Marginals of an arbitrary path law equal the specified transition-kernel
powers. This is the precise, inspectable coupling condition needed to use
the uniform finite-window kernel-access lemma. -/
def HasKernelTargetMarginals
    {State Path : Type*} [MeasurableSpace State] [MeasurableSpace Path]
    (κ : ProbabilityTheory.Kernel State State) (target : Set State)
    (pathLaw : State → Measure Path) (atTime : Path → Nat → State) : Prop :=
  ∀ x k, pathLaw x {ω | atTime ω k ∈ target} =
    (κ ^ k) x target

/-- A *specified* set of paths can only be reached by a path which visits
the target at one of the first N+1 indices. The reverse implication below
means each coordinate visit belongs to the finite-window hitting event. -/
def VisitsWithin
    {State Path : Type*} (atTime : Path → Nat → State)
    (target : Set State) (N : Nat) : Set Path :=
  {ω | ∃ k : Nat, k ≤ N ∧ atTime ω k ∈ target}

/-- The actual finite-window visit event dominates each individual-time
visit event. No independence or aperiodicity assumption is needed. -/
theorem visitsWithin_contains_single
    {State Path : Type*} (atTime : Path → Nat → State)
    (target : Set State) (N k : Nat) (hk : k ≤ N) :
    {ω | atTime ω k ∈ target} ⊆ VisitsWithin atTime target N := by
  intro ω hω
  exact ⟨k, hk, hω⟩

/-- Given the *correct* target marginals of a path law, a finite irreducible
Markov kernel admits a common finite-block hitting-event lower bound.
It is recorded without unsafe division in ENNReal:
  δ ≤ (N+1) * Pr(at least one visit in the block).
The path-space construction itself is intentionally a separate obligation. -/
theorem finiteIrreducibleKernel_window_hit_mass
    {State Path : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSpace Path]
    (κ : ProbabilityTheory.Kernel State State)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [ProbabilityTheory.Kernel.IsIrreducible reference κ]
    (pathLaw : State → Measure Path) (atTime : Path → Nat → State)
    (hmarginal : ∀ (x : State) (k : Nat),
      pathLaw x {ω | atTime ω k ∈ target} = (κ ^ k) x target) :
    ∃ N : Nat, ∃ δ : ENNReal, 0 < δ ∧
      ∀ x : State, δ ≤
        ((N + 1 : Nat) : ENNReal) *
          pathLaw x (VisitsWithin atTime target N) := by
  classical
  obtain ⟨N, δ, hδ, hwindow⟩ :=
    finiteIrreducibleKernel_uniform_window_mass
      κ reference target htarget hpositive
  refine ⟨N, δ, hδ, ?_⟩
  intro x
  calc
    δ ≤ ∑ k ∈ Finset.range (N + 1), (κ ^ k) x target := hwindow x
    _ = ∑ k ∈ Finset.range (N + 1),
          pathLaw x {ω | atTime ω k ∈ target} := by
      apply Finset.sum_congr rfl
      intro k _
      exact (hmarginal x k).symm
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          pathLaw x (VisitsWithin atTime target N) := by
      apply Finset.sum_le_sum
      intro k hk
      exact measure_mono (visitsWithin_contains_single
        atTime target N k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = ((N + 1 : Nat) : ENNReal) *
          pathLaw x (VisitsWithin atTime target N) := by
      simp [Finset.sum_const, nsmul_eq_mul]

end ECRuntimeMOCO
