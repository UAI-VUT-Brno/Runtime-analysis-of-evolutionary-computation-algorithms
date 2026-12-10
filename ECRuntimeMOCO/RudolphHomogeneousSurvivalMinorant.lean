import ECRuntimeMOCO.RudolphHomogeneousEntryAbsorption

/-!
# C1 / Stage 649: contract non-target mass at each homogeneous history

The constructed Ionescu--Tulcea kernels inherit the original homogeneous
Markov entry and absorption hypotheses. For *every finite history*, their
normalized next-step probability of staying outside the target is at most
`1-delta`. This is the conditional step needed in a genuine path-survival
argument; identifying the path law's cylinders/marginals remains open.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Every history (including those whose current state is already inside
the absorbing target) has next-step outside-target probability bounded by
`1-delta`. The kernel is the genuine homogeneous source kernel. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_survival_le
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : delta ≤ 1)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (t : Nat) (history : (i : Finset.Iic t) → State) :
    (model.homogeneousHistoryKernel t) history model.targetᶜ ≤
      1 - delta := by
  letI : IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    model.homogeneousHistoryKernel_markov t
  letI : IsProbabilityMeasure ((model.homogeneousHistoryKernel t) history) :=
    inferInstance
  rw [prob_compl_eq_one_sub model.target_measurable]
  exact tsub_le_tsub_left
    (model.homogeneousHistoryKernel_uniform_entry
      delta hdelta habs hentry t history) 1

end ECRuntimeMOCO
