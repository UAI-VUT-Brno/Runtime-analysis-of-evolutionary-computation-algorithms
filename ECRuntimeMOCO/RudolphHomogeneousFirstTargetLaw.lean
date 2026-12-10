import ECRuntimeMOCO.RudolphHomogeneousFirstMarginal

/-!
# C1 / Stage 659: first-step target entry of the actual trajectory kernel

Stage 654 identifies the first path-coordinate marginal as the original
homogeneous Markov transition. The resulting target probability and its
entry/absorption minorant are now exposed for a deterministic start.
This is still a one-step statement: all-time path marginals and almost-sure
absorption are separate obligations.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- The target mass of the first marginal of the Ionescu--Tulcea
trajectory kernel equals the target mass of the original source kernel. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_first_target_mass
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) :
    (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) model.target =
      model.kernel start model.target := by
  rw [model.homogeneousTrajectoryKernel_start_next]

/-- A positive uniform source-target entry bound also applies to the
actual first-time coordinate of the constructed trajectory kernel. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_first_entry_ge
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State)
    (delta : ENNReal) (hdelta : delta ≤ 1)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target) :
    delta ≤ (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) model.target := by
  rw [model.homogeneousTrajectoryKernel_first_target_mass]
  by_cases hx : start ∈ model.target
  · rw [habs start hx]
    exact hdelta
  · exact hentry start hx

end ECRuntimeMOCO
