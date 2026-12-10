import ECRuntimeMOCO.RudolphSurvivalMonotonicity

/-!
# C1 / Stage 554: point-started convergence of a normalized Markov law

Rudolph's uniform target-entry criterion should apply from every point,
not only after averaging over an arbitrary initial distribution. This
specialization uses Mathlib's Dirac probability measure and the genuine
iterated kernel laws, preserving the exact geometric tail constant.
The final process-level equality between target occupancy and the
first-hitting-time event is still a separate formalization target.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- From a deterministic initial state, the probability of remaining
outside an absorbing target after t transitions has geometric decay. -/
theorem MarkovTargetKernel.dirac_survival_le_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) (t : Nat) :
    model.iteratedLaw (Measure.dirac start) t model.targetᶜ ≤
      (1 - delta) ^ t := by
  have hstart : (Measure.dirac start) Set.univ = 1 := by simp
  have hbound := model.iteratedLaw_survival_geometric
    delta habs hentry (Measure.dirac start) t
  have hle : (Measure.dirac start) model.targetᶜ ≤ 1 := by
    calc
      (Measure.dirac start) model.targetᶜ ≤
          (Measure.dirac start) Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := hstart
  calc
    model.iteratedLaw (Measure.dirac start) t model.targetᶜ ≤
        (1 - delta) ^ t * (Measure.dirac start) model.targetᶜ := hbound
    _ ≤ (1 - delta) ^ t * 1 := mul_le_mul_right hle _
    _ = (1 - delta) ^ t := by simp

/-- Equivalently, the probability of being in the target at time t is
at least one minus the geometric failure bound. -/
theorem MarkovTargetKernel.dirac_target_mass_ge
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) (t : Nat) :
    1 - (1 - delta) ^ t ≤
      model.iteratedLaw (Measure.dirac start) t model.target := by
  have hstart : (Measure.dirac start) Set.univ = 1 := by simp
  exact model.iteratedLaw_target_mass_ge
    delta habs hentry (Measure.dirac start) hstart t

end ECRuntimeMOCO
