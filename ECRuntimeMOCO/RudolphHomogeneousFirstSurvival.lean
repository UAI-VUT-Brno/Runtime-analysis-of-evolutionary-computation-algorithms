import ECRuntimeMOCO.RudolphHomogeneousFirstTargetLaw
import ECRuntimeMOCO.RudolphHomogeneousSurvivalMinorant

/-!
# C1 / Stage 669: genuine first-trajectory survival contraction

The actual homogeneous Ionescu--Tulcea trajectory kernel inherits the
history-conditioned target-entry estimate at time one. This is a verified
first-coordinate statement, not an all-time marginal assertion.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Under absorbing-target and uniform entry hypotheses, the actual
first marginal of the constructed trajectory has outside-target mass at
most 1-delta, for *every* deterministic starting history. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_first_survival_le
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State)
    (delta : ENNReal) (hdelta : delta ≤ 1)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target) :
    (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) model.targetᶜ ≤ 1 - delta := by
  rw [model.homogeneousTrajectoryKernel_map_next]
  exact model.homogeneousHistoryKernel_survival_le
    delta hdelta habs hentry 0 (fun _ : Finset.Iic 0 => start)

end ECRuntimeMOCO
