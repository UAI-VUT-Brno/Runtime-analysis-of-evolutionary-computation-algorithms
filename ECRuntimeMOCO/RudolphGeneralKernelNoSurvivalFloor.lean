import ECRuntimeMOCO.RudolphMeasureSurvivalIteration
import ECRuntimeMOCO.RudolphPositiveEntryAlmostSure

/-!
# C1 / Stage 619: vanishing persistent survival lower bounds

For a genuinely measurable, normalized general-state Markov kernel,
positive uniform target-entry mass and target absorption already imply
geometric contraction of the outside-target mass of the iterated law.
Mathlib's `ENNReal.eq_zero_of_le_mul_pow` rules out any nonzero number
that lower-bounds that outside-target mass at every time. This is a
state-distribution theorem; path-space convergence still requires the
correct homogeneous Ionescu--Tulcea marginal bridge.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any time-uniform lower bound for target non-occupation under the actual
iterated normalized kernel law must be zero, provided the initial law is a
dirac probability and target entry has a strictly positive minorant. -/
theorem MarkovTargetKernel.no_positive_survival_floor
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) (floor : ENNReal)
    (hlower : ∀ t : Nat,
      floor ≤ model.iteratedLaw (Measure.dirac start) t model.targetᶜ) :
    floor = 0 := by
  have hcontract : 1 - delta < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hdelta)
  have hinit : (Measure.dirac start) model.targetᶜ ≤ (1 : ENNReal) := by
    letI : IsProbabilityMeasure (Measure.dirac start) := inferInstance
    calc
      (Measure.dirac start) model.targetᶜ ≤
          (Measure.dirac start) Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  apply ENNReal.eq_zero_of_le_mul_pow
    (ε := (1 : NNReal)) hcontract
  intro t
  calc
    floor ≤ model.iteratedLaw (Measure.dirac start) t model.targetᶜ :=
      hlower t
    _ ≤ (1 - delta) ^ t * (Measure.dirac start) model.targetᶜ :=
      model.iteratedLaw_survival_geometric delta habs hentry
        (Measure.dirac start) t
    _ ≤ (1 - delta) ^ t * 1 := mul_le_mul_right hinit _
    _ = ((1 : NNReal) : ENNReal) * (1 - delta) ^ t := by simp

end ECRuntimeMOCO
