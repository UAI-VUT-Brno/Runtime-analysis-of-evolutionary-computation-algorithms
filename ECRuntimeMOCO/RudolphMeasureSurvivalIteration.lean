import ECRuntimeMOCO.RudolphRestrictedContraction

/-!
# C1 / F1, Stage 529: measurable-law survival recursion

This is the measure-level geometric-survival step missing between the
normalized Markov kernel and Rudolph's finite-horizon convergence bound.
It applies to any sequence of state distributions whose *outside-target*
Chapman--Kolmogorov identity is established. We do not assume that arbitrary
families of transition measures define such a process: constructing the
corresponding Mathlib Ionescu--Tulcea law is still an explicit obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Iterating the verified restricted-kernel contraction gives a geometric
upper bound on outside-target state mass at every finite time horizon. -/
theorem MarkovTargetKernel.survivalMass_le_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (laws : Nat → Measure State)
    (hpropagate : ∀ t,
      laws (t + 1) model.targetᶜ =
        (∫⁻ x in model.targetᶜ,
          model.kernel x model.targetᶜ ∂(laws t)))
    (t : Nat) :
    laws t model.targetᶜ ≤
      (1 - delta) ^ t * laws 0 model.targetᶜ := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        laws (t + 1) model.targetᶜ =
            (∫⁻ x in model.targetᶜ,
              model.kernel x model.targetᶜ ∂(laws t)) := hpropagate t
        _ ≤ (1 - delta) * laws t model.targetᶜ :=
          model.outsideMass_restricted_contract delta habs hentry (laws t)
        _ ≤ (1 - delta) *
            ((1 - delta) ^ t * laws 0 model.targetᶜ) :=
          mul_le_mul_right ih (1 - delta)
        _ = (1 - delta) ^ (t + 1) * laws 0 model.targetᶜ := by
          rw [pow_succ]
          ac_rfl

/-- For an initially normalized state distribution, the preceding bound
has unit initial mass and therefore the familiar geometric form. -/
theorem MarkovTargetKernel.probabilitySurvival_le_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (laws : Nat → Measure State)
    (hstart : laws 0 Set.univ = 1)
    (hpropagate : ∀ t,
      laws (t + 1) model.targetᶜ =
        (∫⁻ x in model.targetᶜ,
          model.kernel x model.targetᶜ ∂(laws t)))
    (t : Nat) :
    laws t model.targetᶜ ≤ (1 - delta) ^ t := by
  have hinitial : laws 0 model.targetᶜ ≤ 1 := by
    calc
      laws 0 model.targetᶜ ≤ laws 0 Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := hstart
  calc
    laws t model.targetᶜ ≤ (1 - delta) ^ t * laws 0 model.targetᶜ :=
      model.survivalMass_le_geometric delta habs hentry laws hpropagate t
    _ ≤ (1 - delta) ^ t * 1 := mul_le_mul_right hinitial _
    _ = (1 - delta) ^ t := by simp

end ECRuntimeMOCO
