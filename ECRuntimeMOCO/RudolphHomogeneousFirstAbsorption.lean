import ECRuntimeMOCO.RudolphHomogeneousFirstTargetLaw

/-!
# C1 / Stage 664: first trajectory step under absorption and entry

The constructed normalized Ionescu--Tulcea kernel has the genuine source
kernel as its first marginal. Consequently, an absorbing target is hit
with probability one after the first transition when the start is already
in the target; outside starts inherit the uniform positive entry bound.
This does not assert the still-open all-time marginal induction.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- A source-absorbing target has time-one probability one under the
actual constructed homogeneous Markov trajectory kernel. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_first_absorbed
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State)
    (habs : forall x, x ∈ model.target -> model.kernel x model.target = 1)
    (hstart : start ∈ model.target) :
    (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) model.target = 1 := by
  rw [model.homogeneousTrajectoryKernel_first_target_mass]
  exact habs start hstart

/-- The actual time-one trajectory target probability is positive
from any initial state if the original Markov kernel has a strictly
positive uniform target-entry minorant. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_first_positive
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State)
    (delta : ENNReal) (hpos : 0 < delta) (hdelta : delta ≤ 1)
    (habs : forall x, x ∈ model.target -> model.kernel x model.target = 1)
    (hentry : forall x, x ∉ model.target ->
      delta ≤ model.kernel x model.target) :
    0 < (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) model.target := by
  exact lt_of_lt_of_le hpos
    (model.homogeneousTrajectoryKernel_first_entry_ge
      start delta hdelta habs hentry)

end ECRuntimeMOCO
