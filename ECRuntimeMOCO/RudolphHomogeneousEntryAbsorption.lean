import ECRuntimeMOCO.RudolphHomogeneousTrajectoryLaw

/-!
# C1 / Stage 644: source-kernel absorption and entry on finite histories

The homogeneous Ionescu--Tulcea history kernel is not an arbitrary kernel:
it is literally Rudolph's source transition evaluated at the most recent
state. Consequently both the uniform target-entry bound and absorbing
target condition transfer to every history. This is the transition-law
bridge needed for pathwise convergence, but not the still-open proof of
all trajectory marginals.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- The homogeneous history kernel inherits exactly the target-entry
minorant of the source Markov transition, at each time and history. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_entry_ge
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (t : Nat) (history : (i : Finset.Iic t) → State)
    (hlast : history ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∉ model.target) :
    delta ≤ (model.homogeneousHistoryKernel t) history model.target := by
  rw [model.homogeneousHistoryKernel_apply]
  exact hentry _ hlast

/-- Once the most recent history state is in an absorbing target, the
next-state history kernel stays in the target with probability one. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_absorbing
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (t : Nat) (history : (i : Finset.Iic t) → State)
    (hlast : history ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ model.target) :
    (model.homogeneousHistoryKernel t) history model.target = 1 := by
  rw [model.homogeneousHistoryKernel_apply]
  exact habs _ hlast

/-- The two source conditions jointly give a uniform entry lower bound
for *every* finite history, whether its last state is in the target or
not. It retains the genuine Markov dependence on the last state. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_uniform_entry
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : delta ≤ 1)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (t : Nat) (history : (i : Finset.Iic t) → State) :
    delta ≤ (model.homogeneousHistoryKernel t) history model.target := by
  by_cases hx : history ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ model.target
  · rw [model.homogeneousHistoryKernel_absorbing habs t history hx]
    exact hdelta
  · exact model.homogeneousHistoryKernel_entry_ge delta hentry t history hx

end ECRuntimeMOCO
