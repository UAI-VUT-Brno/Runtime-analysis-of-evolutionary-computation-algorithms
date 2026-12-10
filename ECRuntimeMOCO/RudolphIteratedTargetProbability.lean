import ECRuntimeMOCO.RudolphIteratedLawNormalization

/-!
# C1 / Rudolph (1996), Stage 544: normalized laws and quantitative success mass

The Stage 534 construction composes actual measurable Markov kernels.
Stage 539 establishes total-mass conservation. We now turn the resulting
geometric survival bound into a *target-probability* certificate under an
absorbing elitist transition. This is a theorem about the actual iterated
state laws, not merely an assumed numerical recurrence. Identifying the
law with a first-hitting event of the Ionescu--Tulcea process remains open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The recursively composed Markov law is a probability measure at every
finite time when initialized with a probability measure. -/
theorem MarkovTargetKernel.iteratedLaw_isProbability
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (initial : Measure State) (hinit : initial Set.univ = 1)
    (t : Nat) :
    IsProbabilityMeasure (model.iteratedLaw initial t) :=
  ⟨model.iteratedLaw_univ initial hinit t⟩

/-- Geometric upper control of the *actual* non-target state mass yields
quantitative lower control of the successful target-state probability. -/
theorem MarkovTargetKernel.iteratedLaw_target_mass_ge
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (initial : Measure State) (hinit : initial Set.univ = 1)
    (t : Nat) :
    1 - (1 - delta) ^ t ≤
      model.iteratedLaw initial t model.target := by
  have hsurv := model.iteratedLaw_survival_geometric
    delta habs hentry initial t
  have hstart : initial model.targetᶜ ≤ 1 := by
    calc
      initial model.targetᶜ ≤ initial Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := hinit
  have hbound :
      model.iteratedLaw initial t model.targetᶜ ≤ (1 - delta) ^ t := by
    calc
      model.iteratedLaw initial t model.targetᶜ ≤
          (1 - delta) ^ t * initial model.targetᶜ := hsurv
      _ ≤ (1 - delta) ^ t * 1 := mul_le_mul_right hstart _
      _ = (1 - delta) ^ t := by simp
  haveI : IsProbabilityMeasure (model.iteratedLaw initial t) :=
    model.iteratedLaw_isProbability initial hinit t
  calc
    1 - (1 - delta) ^ t ≤
        1 - model.iteratedLaw initial t model.targetᶜ :=
      tsub_le_tsub_left hbound 1
    _ = model.iteratedLaw initial t model.target := by
      simpa only [compl_compl] using
        (prob_compl_eq_one_sub
          (μ := model.iteratedLaw initial t)
          model.target_measurable.compl).symm

end ECRuntimeMOCO
