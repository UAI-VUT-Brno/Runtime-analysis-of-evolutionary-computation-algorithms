import ECRuntimeMOCO.Rudolph1996
import Mathlib.Probability.Kernel.Basic

/-!
# C1: normalized measurable Markov kernel interface

`TargetTransition` deliberately permits arbitrary families of measures for
specification. This separate, stronger model uses Mathlib's measurable kernel
and its `IsMarkovKernel` normalization witness. It is the required input for
a forthcoming Ionescu--Tulcea process construction; it does not by itself
assert a runtime theorem.
-/

namespace ECRuntimeMOCO

/-- A measurable stochastic transition kernel with a measurable target. -/
structure MarkovTargetKernel (State : Type*) [MeasurableSpace State] where
  kernel : ProbabilityTheory.Kernel State State
  isMarkov : ProbabilityTheory.IsMarkovKernel kernel
  target : Set State
  target_measurable : MeasurableSet target

/-- Forgetting normalization retains the exact one-step transition laws. -/
def MarkovTargetKernel.asTargetTransition
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) : TargetTransition State :=
  { transition := fun x => model.kernel x
    target := model.target
    target_measurable := model.target_measurable }

/-- The measurable kernel has the same target-entry mass when viewed via the
legacy lightweight specification. -/
@[simp] theorem MarkovTargetKernel.targetMass_asTargetTransition
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (x : State) :
    targetMass model.asTargetTransition x = model.kernel x model.target := by
  rfl

/-- Every Mathlib Markov-kernel entry bound entails the existing specification
predicate; this is not yet a survival statement about a stochastic process. -/
theorem MarkovTargetKernel.uniformEntry_asTargetTransition
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (δ : ENNReal)
    (hentry : ∀ x, x ∉ model.target → δ ≤ model.kernel x model.target) :
    uniformEntry model.asTargetTransition δ := by
  intro x hx
  exact hentry x hx

end ECRuntimeMOCO
