import ECRuntimeMOCO.RudolphAbstractCompleteConvergence
import ECRuntimeMOCO.MarkovTargetKernel

/-!
# C1, Stage 504: the actual Markov-kernel complement bound

Mathlib's `IsMarkovKernel` supplies normalization. Its probability-complement
lemma converts a uniform lower bound on entry into a target into the precise
upper bound on remaining outside it. This is the one-step ingredient needed
for a process-level conditional survival recursion, rather than an assumed
scalar recurrence.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- From a normalized Markov kernel, a target-entry lower bound `δ` gives
an outside-target transition mass at most `1-δ`. -/
theorem MarkovTargetKernel.outsideMass_le_one_sub
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (δ : ENNReal)
    (hentry : ∀ x, x ∉ model.target → δ ≤ model.kernel x model.target)
    (x : State) (hx : x ∉ model.target) :
    model.kernel x model.targetᶜ ≤ 1 - δ := by
  letI : IsProbabilityMeasure (model.kernel x) :=
    model.isMarkov.isProbabilityMeasure x
  rw [prob_compl_eq_one_sub model.target_measurable]
  exact tsub_le_tsub_left (hentry x hx) 1

/-- Once a normalized kernel assigns mass one to the target, there is no
one-step probability of escaping to its complement. -/
theorem MarkovTargetKernel.outsideMass_zero_of_targetMass_one
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (x : State)
    (h : model.kernel x model.target = 1) :
    model.kernel x model.targetᶜ = 0 := by
  letI : IsProbabilityMeasure (model.kernel x) :=
    model.isMarkov.isProbabilityMeasure x
  rw [prob_compl_eq_one_sub model.target_measurable, h]
  simp

end ECRuntimeMOCO
