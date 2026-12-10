import ECRuntimeMOCO.RudolphDiracTrajMeasureBridge
import ECRuntimeMOCO.HomogeneousTrajJointSuccessor

/-!
C1 B2: next-state/history factorization of Rudolph's original general
measurable-space trajectory measure. This is the nonfinite analogue of
VVActualJointSuccessor; both reuse a single Mathlib joint-law theorem.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The original homogeneous path measure factors through the *same*
history at t and the genuine source transition, rather than a proxy. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_jointSuccessor
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State =>
        (Preorder.frestrictLe t path, path (t + 1)))
      (model.homogeneousTrajectoryLaw start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
       (fun k => model.homogeneousHistoryKernel k) 0 t)
       (fun _ : Finset.Iic 0 => start)).compProd
       (model.homogeneousHistoryKernel t) := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  rw [model.homogeneousTrajectoryLaw_eq_kernelStart start]
  unfold MarkovTargetKernel.homogeneousTrajectoryKernel
  exact homogeneousTraj_jointSuccessor
    (fun k => model.homogeneousHistoryKernel k)
    (fun _ : Finset.Iic 0 => start) t

end ECRuntimeMOCO
