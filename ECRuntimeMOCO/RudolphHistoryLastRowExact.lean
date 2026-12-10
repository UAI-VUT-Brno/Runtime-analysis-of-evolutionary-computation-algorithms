import ECRuntimeMOCO.RudolphActualNextStateHistoryBind
import ECRuntimeMOCO.RudolphDiracTrajMeasureBridge
import ECRuntimeMOCO.RudolphTimeZeroPrefixLaw
import ECRuntimeMOCO.HomogeneousBindViaHistoryLast

/-! C1-B2 genuine general-state homogeneous Markov recursion, not a
finite-state approximation. The actual Ionescu–Tulcea path measure,
partial trajectory, and history-last source kernel are used directly. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

theorem MarkovTargetKernel.homogeneousTrajectory_historyRow_eq
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    model.homogeneousHistoryKernel t history =
      model.kernel (history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  exact model.homogeneousHistoryKernel_apply t history

/-- Critical C1 law: the actual homogeneous path's (t+1) marginal is
its own time-t marginal propagated by the source model.kernel. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_stateMarginalRecursion
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    (Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryLaw start)).bind model.kernel := by
  let μhist : Measure ((i : Finset.Iic t) → State) :=
    (Kernel.partialTraj (X := fun _ : Nat => State)
      (fun k => model.homogeneousHistoryKernel k) 0 t)
      (fun _ : Finset.Iic 0 => start)
  let last : ((i : Finset.Iic t) → State) → State :=
    fun history => history ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have hlast : Measurable last := measurable_pi_apply _
  have hrow : ∀ hist, (model.homogeneousHistoryKernel t) hist =
      model.kernel (last hist) := by
    intro hist
    exact model.homogeneousTrajectory_historyRow_eq t hist
  have hprefix : Measure.map (Preorder.frestrictLe t)
      (model.homogeneousTrajectoryLaw start) = μhist := by
    rw [model.homogeneousTrajectoryLaw_eq_kernelStart]
    exact model.homogeneousTrajectoryKernel_start_prefix start t
  have hcoord : Measure.map last μhist =
      Measure.map (fun path : Nat → State => path t)
        (model.homogeneousTrajectoryLaw start) := by
    rw [← hprefix]
    rw [Measure.map_map hlast (by fun_prop)]
    rfl
  calc
    Measure.map (fun path : Nat → State => path (t + 1))
        (model.homogeneousTrajectoryLaw start) =
        μhist.bind (model.homogeneousHistoryKernel t) :=
          model.homogeneousTrajectoryLaw_nextState_historyBind start t
    _ = μhist.bind (fun hist => model.kernel (last hist)) := by
          congr 1
    _ = (μhist.map last).bind model.kernel :=
          homogeneous_bind_historyLast μhist model.kernel last hlast
    _ = _ := by rw [hcoord]

end ECRuntimeMOCO
