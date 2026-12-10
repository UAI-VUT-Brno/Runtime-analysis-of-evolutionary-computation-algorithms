import ECRuntimeMOCO.RudolphIteratedKernelLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C1 / Stage 624: general-state iterated-law survival converges to zero

The Mathlib-normalized general-state kernel and a proper uniform target
entry minorant give a geometric survival envelope. Unlike a merely
nonzero-floor exclusion, this theorem proves actual convergence of the
iterated state-distribution outside-target mass to zero in ENNReal.
It applies to any normalized initial law, not only a point mass. Proving
that the homogeneous Ionescu--Tulcea path measure has these marginals is
a separate remaining step.
-/

open MeasureTheory Filter

namespace ECRuntimeMOCO

/-- For any probability initial state law, an absorbing normalized
Markov kernel with uniformly positive target-entry mass has non-target
state probability converging to zero. -/
theorem MarkovTargetKernel.iterated_survival_tendsto_zero
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (initial : Measure State) (hprob : IsProbabilityMeasure initial) :
    Tendsto (fun t : Nat => model.iteratedLaw initial t model.targetᶜ)
      atTop (nhds 0) := by
  letI : IsProbabilityMeasure initial := hprob
  have hcontract : 1 - delta < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hdelta)
  have hinit : initial model.targetᶜ ≤ (1 : ENNReal) := by
    calc
      initial model.targetᶜ ≤ initial Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hbound (t : Nat) :
      model.iteratedLaw initial t model.targetᶜ ≤ (1 - delta) ^ t := by
    calc
      model.iteratedLaw initial t model.targetᶜ ≤
          (1 - delta) ^ t * initial model.targetᶜ :=
        model.iteratedLaw_survival_geometric delta habs hentry initial t
      _ ≤ (1 - delta) ^ t * 1 := mul_le_mul_right hinit _
      _ = (1 - delta) ^ t := by simp
  have hlim : Tendsto (fun t : Nat => (1 - delta) ^ t)
      atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcontract
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun t : Nat => model.iteratedLaw initial t model.targetᶜ)
    (g := fun _ : Nat => (0 : ENNReal))
    (h := fun t : Nat => (1 - delta) ^ t)
    tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (fun _ => bot_le))
    (Filter.Eventually.of_forall hbound)

end ECRuntimeMOCO
