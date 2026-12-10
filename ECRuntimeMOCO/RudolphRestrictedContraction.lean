import ECRuntimeMOCO.RudolphOneStepAverage

/-!
# C1, Stage 519: conditional survival contraction

The correct one-step estimate is on the *outside-target part* of an
arbitrary current state law, not merely on the unconditional average.
It is the exact integral inequality required by the Chapman--Kolmogorov
survival recursion for Rudolph's (1996) elitist process. The identification
with the propagated law is a distinct remaining kernel-composition step.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Under an absorbing target and a uniform entry minorant, the mass
that remains outside from the currently outside states contracts by 1-δ.
The input law need not be normalized; this is a kernel-level inequality. -/
theorem MarkovTargetKernel.outsideMass_restricted_contract
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (δ : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      δ ≤ model.kernel x model.target)
    (μ : Measure State) :
    (∫⁻ x in model.targetᶜ, model.kernel x model.targetᶜ ∂μ) ≤
      (1 - δ) * μ model.targetᶜ := by
  calc
    (∫⁻ x in model.targetᶜ, model.kernel x model.targetᶜ ∂μ) ≤
        ∫⁻ _x in model.targetᶜ, (1 - δ) ∂μ := by
      apply setLIntegral_mono' model.target_measurable.compl
      intro x _hx
      exact model.outsideMass_le_one_sub_of_absorption
        δ habs hentry x
    _ = (1 - δ) * μ model.targetᶜ :=
      setLIntegral_const model.targetᶜ (1 - δ)

end ECRuntimeMOCO
