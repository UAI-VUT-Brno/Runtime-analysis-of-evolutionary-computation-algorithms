import ECRuntimeMOCO.VVFullObservationBatch
import ECRuntimeMOCO.MarkovTargetKernel
import Mathlib.Probability.Kernel.Irreducible

/-!
# M1, Stage 501: finite irreducibility yields a uniform finite access horizon

The primary paper assumes a genuinely irreducible **finite** observation
Markov chain; a direct one-step full-support replacement would strengthen its
hypotheses.  Mathlib's `Kernel.IsIrreducible` captures multi-step positive
reachability. On a finite state space the (possibly state-dependent) access
lengths have a common finite upper bound.  This is a real probability-kernel
lemma, but it does not yet prove almost-sure visitation or the cover time.
-/

namespace ECRuntimeMOCO

/-- Positive-measure target sets are reachable from *every* starting state
within a uniformly bounded number of steps, in the sense that each start
admits a possibly different positive-probability path length `k ≤ N`.
No aperiodicity, one-step full support or equal path lengths are assumed. -/
theorem finiteIrreducibleKernel_bounded_access
    {State : Type*} [Fintype State] [MeasurableSpace State]
    (κ : ProbabilityTheory.Kernel State State)
    (φ : MeasureTheory.Measure State)
    (target : Set State) (htarget : MeasurableSet target)
    (hpositive : 0 < φ target)
    [hIrred : ProbabilityTheory.Kernel.IsIrreducible φ κ] :
    ∃ N : Nat, ∀ x : State, ∃ k : Nat,
      k ≤ N ∧ 0 < (κ ^ k) x target := by
  classical
  have hreach (x : State) :
      ∃ k : Nat, 0 < (κ ^ k) x target :=
    hIrred.irreducible htarget hpositive x
  let boundIndex : State → Nat := fun x => Classical.choose (hreach x)
  refine ⟨Finset.univ.sup boundIndex, ?_⟩
  intro x
  refine ⟨boundIndex x, Finset.le_sup (Finset.mem_univ x), ?_⟩
  exact Classical.choose_spec (hreach x)

/-- Applying the bounded-access result to the normalized kernel model.
This retains the paper's irreducibility rather than a stronger hypothesis. -/
theorem MarkovTargetKernel.finite_irreducible_access
    {State : Type*} [Fintype State] [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (φ : MeasureTheory.Measure State)
    (hpositive : 0 < φ model.target)
    [ProbabilityTheory.Kernel.IsIrreducible φ model.kernel] :
    ∃ N : Nat, ∀ x : State, ∃ k : Nat,
      k ≤ N ∧ 0 < (model.kernel ^ k) x model.target := by
  exact finiteIrreducibleKernel_bounded_access
    model.kernel φ model.target model.target_measurable hpositive

end ECRuntimeMOCO
