import ECRuntimeMOCO.RudolphAbsorbingContraction

/-!
# C1, Stage 514: average outside-target contraction for Markov kernels

A one-step conditional bound can be integrated against *any* probability
law of the current state. This is the analytic half of the Chapman--Kolmogorov
survival recurrence, without constructing a path-space process or assuming
independence across generations.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Averaging the normalized kernel's outside-target mass over any current
state distribution cannot exceed the uniform conditional bound. -/
theorem MarkovTargetKernel.average_outsideMass_le
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (δ : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      δ ≤ model.kernel x model.target)
    (μ : Measure State) [IsProbabilityMeasure μ] :
    (∫⁻ x, model.kernel x model.targetᶜ ∂μ) ≤ 1 - δ := by
  have hmono :
      (∫⁻ x, model.kernel x model.targetᶜ ∂μ) ≤
        ∫⁻ _x, (1 - δ) ∂μ := by
    apply lintegral_mono
    intro x
    exact model.outsideMass_le_one_sub_of_absorption δ habs hentry x
  simpa using hmono

/-- With unit entry probability, the expected next-step failure mass
vanishes under every present-state probability distribution. -/
theorem MarkovTargetKernel.average_outsideMass_zero_of_unit_entry
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      1 ≤ model.kernel x model.target)
    (μ : Measure State) [IsProbabilityMeasure μ] :
    (∫⁻ x, model.kernel x model.targetᶜ ∂μ) = 0 := by
  have hbound := model.average_outsideMass_le 1 habs hentry μ
  have hzero : (∫⁻ x, model.kernel x model.targetᶜ ∂μ) ≤ 0 := by
    simpa using hbound
  exact le_antisymm hzero bot_le

end ECRuntimeMOCO
