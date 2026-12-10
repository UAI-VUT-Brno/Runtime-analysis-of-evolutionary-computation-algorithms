import ECRuntimeMOCO.RudolphIteratedKernelLaw
import ECRuntimeMOCO.MarkovKernelEntryBounds

/-!
# C1 / F1, Stage 539: normalized iterated laws and target conservation

The recursively propagated laws from Stage 534 are now shown to remain
probability measures. Unlike a purely numerical survival recurrence, this
uses Mathlib's actual `Measure.bind` and the normalized kernel. It prepares
identification of state-law survival with the path-space first-hitting event.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Composing an arbitrary finite measure with a Markov kernel conserves
its total mass. -/
theorem MarkovTargetKernel.bind_univ
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (μ : Measure State) :
    (μ.bind model.kernel) Set.univ = μ Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ
    (ProbabilityTheory.Kernel.measurable model.kernel).aemeasurable]
  simp [model.totalMass_one]

/-- Every iterated state law is normalized if its initial law is normalized. -/
theorem MarkovTargetKernel.iteratedLaw_univ
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (initial : Measure State) (hinit : initial Set.univ = 1)
    (t : Nat) :
    model.iteratedLaw initial t Set.univ = 1 := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
      change ((model.iteratedLaw initial t).bind model.kernel) Set.univ = 1
      rw [model.bind_univ]
      exact ih

/-- The target and its complement partition unit probability at every
step of the genuine iterated Markov law. This does not yet claim a
pathwise first-hitting-time identification. -/
theorem MarkovTargetKernel.iteratedLaw_partition
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (initial : Measure State) (hinit : initial Set.univ = 1)
    (t : Nat) :
    model.iteratedLaw initial t model.target +
      model.iteratedLaw initial t model.targetᶜ = 1 := by
  have hcomp := measure_add_measure_compl
    (μ := model.iteratedLaw initial t) model.target_measurable
  rw [model.iteratedLaw_univ initial hinit t] at hcomp
  exact hcomp

end ECRuntimeMOCO
