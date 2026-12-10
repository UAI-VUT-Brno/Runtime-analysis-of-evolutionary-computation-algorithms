import ECRuntimeMOCO.RudolphKernelConsequences

/-!
# C1: global entry bounds for normalized absorbing Markov kernels

These are unconditional one-step kernel consequences. They require the
normalization witness from Mathlib, not an arbitrary family of measures.
The process-level survival recursion and complete convergence are separate
open tasks for Rudolph (1996).
-/

namespace ECRuntimeMOCO

/-- Markov normalization ensures unit total outgoing transition mass. -/
theorem MarkovTargetKernel.totalMass_one
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (x : State) :
    model.kernel x Set.univ = 1 := by
  letI := model.isMarkov
  simp

/-- A normalized kernel cannot assign more than unit mass to its target. -/
theorem MarkovTargetKernel.targetMass_le_one
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (x : State) :
    model.kernel x model.target ≤ 1 := by
  calc
    model.kernel x model.target ≤ model.kernel x Set.univ :=
      MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := model.totalMass_one x

/-- Combining uniform entry outside the target with elitist absorption
inside it yields a one-step lower bound from every state. -/
theorem MarkovTargetKernel.entryBound_allStates
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (hdelta : delta ≤ 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (x : State) :
    delta ≤ model.kernel x model.target := by
  by_cases hx : x ∈ model.target
  · rw [habs x hx]
    exact hdelta
  · exact hentry x hx

end ECRuntimeMOCO
