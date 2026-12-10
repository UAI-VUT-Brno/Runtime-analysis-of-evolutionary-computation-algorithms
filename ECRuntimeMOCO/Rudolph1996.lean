import Mathlib

/-!
# C1: Rudolph (1996) - general-search-space elitist convergence

A measurable-state transition specification, separated from its stochastic
process construction. The function `transition` has the type of a family of
measures; measurable dependence on the state and probability normalization
still need to be supplied before claiming this as a Markov kernel.
-/

namespace ECRuntimeMOCO

/-- A measurable target and a state-indexed family of transition measures. -/
structure TargetTransition (State : Type*) [MeasurableSpace State] where
  /-- Candidate one-step transition measures; Markov-kernel laws are separate. -/
  transition : State -> MeasureTheory.Measure State
  /-- Measurable set of satisfactory states. -/
  target : Set State
  /-- The target is measurable. -/
  target_measurable : MeasurableSet target

/-- The transition mass of a desired measurable target. -/
noncomputable def targetMass {State : Type*} [MeasurableSpace State]
    (model : TargetTransition State) (x : State) : ENNReal :=
  model.transition x model.target

/-- An absorbing target has unit target mass from each target state. -/
def absorbsTarget {State : Type*} [MeasurableSpace State]
    (model : TargetTransition State) : Prop :=
  forall x, x ∈ model.target -> targetMass model x = 1

/-- A uniform target-entry lower bound from outside the target. -/
def uniformEntry {State : Type*} [MeasurableSpace State]
    (model : TargetTransition State) (delta : ENNReal) : Prop :=
  forall x, x ∉ model.target -> delta <= targetMass model x

end ECRuntimeMOCO
