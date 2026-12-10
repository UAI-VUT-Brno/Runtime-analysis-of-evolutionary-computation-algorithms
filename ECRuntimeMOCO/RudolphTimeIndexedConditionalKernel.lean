import ECRuntimeMOCO.RudolphHomogeneousFirstMarginal
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# C1 B2: homogeneous Ionescu--Tulcea transition at arbitrary time

Pass A: Apply Mathlib `Kernel.map_traj_succ_self` to the true homogeneous
history kernel starting at time t, then identify the final-history
projection using the previously certified `homogeneousHistoryKernel_apply`.
This proves the time-uniform conditional one-step law without assuming
an all-time marginal. The remaining gap is the `trajMeasure` finite-prefix
composition to connect these history laws to the original time-zero path.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

noncomputable def MarkovTargetKernel.homogeneousTrajectoryFromTime
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat) :
    Kernel ((i : Finset.Iic t) → State) (Nat → State) := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  exact Kernel.traj (X := fun _ : Nat => State)
    (fun k => model.homogeneousHistoryKernel k) t

/-- True kernel law for the next position after an arbitrary observed history. -/
theorem MarkovTargetKernel.homogeneousTrajectoryFromTime_map_next
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat) :
    (model.homogeneousTrajectoryFromTime t).map
      (fun path : Nat → State => path (t + 1)) =
      model.homogeneousHistoryKernel t := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  unfold MarkovTargetKernel.homogeneousTrajectoryFromTime
  simpa using (Kernel.map_traj_succ_self
    (X := fun _ : Nat => State)
    (κ := fun k => model.homogeneousHistoryKernel k)
    (a := t))

/-- At every time index the conditional next-state distribution is the
original Markov kernel at the last state, not an unrelated surrogate. -/
theorem MarkovTargetKernel.homogeneousTrajectoryFromTime_next_row
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    ((model.homogeneousTrajectoryFromTime t).map
      (fun path : Nat → State => path (t + 1))) history =
      model.kernel (history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  rw [model.homogeneousTrajectoryFromTime_map_next]
  exact model.homogeneousHistoryKernel_apply t history

end ECRuntimeMOCO
