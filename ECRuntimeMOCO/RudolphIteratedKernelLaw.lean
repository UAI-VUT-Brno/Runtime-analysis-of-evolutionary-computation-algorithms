import ECRuntimeMOCO.RudolphMeasureSurvivalIteration
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# C1 / F1, Stage 534: genuine Markov-kernel propagation, no assumed recurrence

Mathlib's `Measure.bind` composes a state measure with a *measurable*
normalized kernel.  The recursively defined laws therefore satisfy their
Chapman--Kolmogorov update by construction. Under elitist absorption the
mass that remains outside the target contracts geometrically. This is a
law-of-states result; a path-space first-hitting-time variable still needs
an Ionescu--Tulcea construction to match Rudolph (1996) verbatim.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The law after `t` actual kernel steps, starting at an arbitrary law. -/
noncomputable def MarkovTargetKernel.iteratedLaw
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (initial : Measure State) :
    Nat → Measure State
  | 0 => initial
  | t + 1 => (model.iteratedLaw initial t).bind model.kernel

/-- Absorption eliminates all target-state contributions to the integral
of the next-step outside-target probability. This follows from the actual
Mathlib measure/kernel bind, not from an assumed law propagation equation. -/
theorem MarkovTargetKernel.bind_outside_mass_le
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (mu : Measure State) :
    (mu.bind model.kernel) model.targetᶜ ≤
      (1 - delta) * mu model.targetᶜ := by
  have hbind :
      (mu.bind model.kernel) model.targetᶜ =
        (∫⁻ x, model.kernel x model.targetᶜ ∂mu) := by
    exact Measure.bind_apply model.target_measurable.compl
      (ProbabilityTheory.Kernel.measurable model.kernel).aemeasurable
  have hpoint (x : State) :
      model.kernel x model.targetᶜ ≤
        (model.targetᶜ).indicator
          (fun _ : State => 1 - delta) x := by
    by_cases hx : x ∈ model.target
    · have hnot : x ∉ model.targetᶜ := by simpa using hx
      rw [model.outsideMass_zero_of_targetMass_one x (habs x hx)]
      simpa only [Set.indicator_of_notMem hnot (fun _ : State => 1 - delta)]
        using (le_refl (0 : ENNReal))
    · have hmem : x ∈ model.targetᶜ := hx
      rw [Set.indicator_of_mem hmem]
      exact model.outsideMass_le_one_sub_of_absorption
        delta habs hentry x
  rw [hbind]
  calc
    (∫⁻ x, model.kernel x model.targetᶜ ∂mu) ≤
        (∫⁻ x, (model.targetᶜ).indicator
          (fun _ : State => 1 - delta) x ∂mu) :=
      lintegral_mono hpoint
    _ = (1 - delta) * mu model.targetᶜ := by
      rw [lintegral_indicator model.target_measurable.compl]
      exact setLIntegral_const model.targetᶜ (1 - delta)

/-- Actual propagated state laws satisfy a geometric survival-mass bound;
no Chapman--Kolmogorov identity appears among the theorem assumptions. -/
theorem MarkovTargetKernel.iteratedLaw_survival_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (initial : Measure State) (t : Nat) :
    model.iteratedLaw initial t model.targetᶜ ≤
      (1 - delta) ^ t * initial model.targetᶜ := by
  induction t with
  | zero => simp [MarkovTargetKernel.iteratedLaw]
  | succ t ih =>
      calc
        model.iteratedLaw initial (t + 1) model.targetᶜ =
            ((model.iteratedLaw initial t).bind model.kernel)
              model.targetᶜ := rfl
        _ ≤ (1 - delta) *
            model.iteratedLaw initial t model.targetᶜ :=
          model.bind_outside_mass_le delta habs hentry _
        _ ≤ (1 - delta) *
            ((1 - delta) ^ t * initial model.targetᶜ) := mul_le_mul_right ih (1 - delta)
        _ = (1 - delta) ^ (t + 1) * initial model.targetᶜ := by
          rw [pow_succ]
          ac_rfl

end ECRuntimeMOCO
