import ECRuntimeMOCO.RudolphIteratedTargetProbability

/-!
# C1 / Rudolph (1996), Stage 549: monotone survival for the real Markov laws

An absorbing target is never lost by the actual `Measure.bind` Markov
iteration. The outside-target probability is therefore nonincreasing, and
its complementary target probability is nondecreasing. This does not assume
an abstract numerical survival recursion. The next bridge is the first-hit
event of the canonical trajectory measure.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Absorption alone ensures that the outside-target mass cannot increase
from one genuine Markov iteration to the next. -/
theorem MarkovTargetKernel.iteratedLaw_outside_succ_le
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (initial : Measure State) (t : Nat) :
    model.iteratedLaw initial (t + 1) model.targetᶜ ≤
      model.iteratedLaw initial t model.targetᶜ := by
  have hentry : ∀ x, x ∉ model.target →
      (0 : ENNReal) ≤ model.kernel x model.target := by
    intro x hx
    exact bot_le
  calc
    model.iteratedLaw initial (t + 1) model.targetᶜ =
        ((model.iteratedLaw initial t).bind model.kernel)
          model.targetᶜ := rfl
    _ ≤ (1 - (0 : ENNReal)) *
        model.iteratedLaw initial t model.targetᶜ :=
      model.bind_outside_mass_le 0 habs hentry _
    _ = model.iteratedLaw initial t model.targetᶜ := by simp

/-- The target mass of the normalized iterated law is nondecreasing,
including from initial laws that already assign mass to the target. -/
theorem MarkovTargetKernel.iteratedLaw_target_le_succ
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (initial : Measure State) (hinit : initial Set.univ = 1)
    (t : Nat) :
    model.iteratedLaw initial t model.target ≤
      model.iteratedLaw initial (t + 1) model.target := by
  have hsurv := model.iteratedLaw_outside_succ_le habs initial t
  have hprob0 : IsProbabilityMeasure (model.iteratedLaw initial t) :=
    model.iteratedLaw_isProbability initial hinit t
  have hprob1 : IsProbabilityMeasure (model.iteratedLaw initial (t + 1)) :=
    model.iteratedLaw_isProbability initial hinit (t + 1)
  have hcomp0 : model.iteratedLaw initial t model.target =
      1 - model.iteratedLaw initial t model.targetᶜ := by
    letI := hprob0
    simpa only [compl_compl] using
      (prob_compl_eq_one_sub
        (μ := model.iteratedLaw initial t)
        model.target_measurable.compl)
  have hcomp1 : model.iteratedLaw initial (t + 1) model.target =
      1 - model.iteratedLaw initial (t + 1) model.targetᶜ := by
    letI := hprob1
    simpa only [compl_compl] using
      (prob_compl_eq_one_sub
        (μ := model.iteratedLaw initial (t + 1))
        model.target_measurable.compl)
  rw [hcomp0, hcomp1]
  exact tsub_le_tsub_left hsurv 1

end ECRuntimeMOCO
