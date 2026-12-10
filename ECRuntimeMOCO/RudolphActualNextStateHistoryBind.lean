import ECRuntimeMOCO.RudolphActualNextStateMarginal
import ECRuntimeMOCO.HomogeneousNextMarginalBind

/-! C1-B2 source-critical next-state marginal on Rudolph's genuine general
measurable-space homogeneous path. This is an honest kernel bind, not an
artificially restarted process or an assumed all-time law. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

theorem MarkovTargetKernel.homogeneousTrajectoryLaw_nextState_historyBind
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (model.homogeneousTrajectoryLaw start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
      (fun k => model.homogeneousHistoryKernel k) 0 t)
      (fun _ : Finset.Iic 0 => start)).bind
        (model.homogeneousHistoryKernel t) := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  rw [model.homogeneousTrajectoryLaw_nextStateMarginal_joint]
  exact homogeneous_map_snd_compProd_eq_bind _ _

end ECRuntimeMOCO
