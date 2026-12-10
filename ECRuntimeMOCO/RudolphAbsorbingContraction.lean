import ECRuntimeMOCO.RudolphKernelFailureMass

/-!
# C1, Stage 509: uniform outside-mass contraction under absorption

The kernel is normalized and measurable by Mathlib's `IsMarkovKernel`.
Combining elitist target absorption with outside-target uniform entry gives
a one-step bound for EVERY state. This eliminates the outside-target case
condition from the estimate that will be integrated in the Markov-process
survival recursion. It is still a kernel statement, not a trajectory theorem.
-/

namespace ECRuntimeMOCO

/-- A normalized absorbing target and an outside-target entry minorant imply
a uniform one-step upper bound on the probability of remaining outside the
target from *any* current state. -/
theorem MarkovTargetKernel.outsideMass_le_one_sub_of_absorption
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (δ : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      δ ≤ model.kernel x model.target)
    (x : State) :
    model.kernel x model.targetᶜ ≤ 1 - δ := by
  by_cases hx : x ∈ model.target
  · rw [model.outsideMass_zero_of_targetMass_one x (habs x hx)]
    exact bot_le
  · exact model.outsideMass_le_one_sub δ hentry x hx

/-- The outside-mass upper bound specializes to zero when the uniform
entry minorant is exactly one. -/
theorem MarkovTargetKernel.outsideMass_zero_of_unit_entry
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      1 ≤ model.kernel x model.target)
    (x : State) :
    model.kernel x model.targetᶜ = 0 := by
  have hbound : model.kernel x model.targetᶜ ≤ 0 := by
    simpa using model.outsideMass_le_one_sub_of_absorption
      1 habs hentry x
  exact le_antisymm hbound bot_le

end ECRuntimeMOCO
