import ECRuntimeMOCO.RudolphTimeIndexedConditionalKernel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# C1 — arbitrary-time finite prefixes for the homogeneous path kernel

Pass A. The full trajectory kernel at time zero is built from the actual
Rudolph homogeneous history kernels. Its finite-prefix projection is
Mathlib's genuine partialTraj, for every t, on general measurable spaces.
The remaining C1-B2 bridge identifies this with the path measure under
a Dirac initial law and proves coordinate marginals equal iteratedLaw.

Pass B. Reuse the Mathlib projective-family theorem directly. Do not
postulate an arbitrary stochastic process or assume countable state space.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- All finite prefixes of the *same* homogeneous trajectory kernel agree
with the true partial Ionescu–Tulcea trajectory law. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_prefix
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat) :
    model.homogeneousTrajectoryKernel.map (Preorder.frestrictLe t) =
      Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  unfold MarkovTargetKernel.homogeneousTrajectoryKernel
  exact Kernel.traj_map_frestrictLe
    (X := fun _ : Nat => State)
    (κ := fun k => model.homogeneousHistoryKernel k) 0 t

/-- Instantiation at a fixed time-zero state; no new path measure. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_start_prefix
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (Preorder.frestrictLe t)
      (model.homogeneousTrajectoryKernel
        (fun _ : Finset.Iic 0 => start)) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start) := by
  letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
    fun k => model.homogeneousHistoryKernel_markov k
  unfold MarkovTargetKernel.homogeneousTrajectoryKernel
  exact Kernel.traj_map_frestrictLe_apply
    (X := fun _ : Nat => State)
    (κ := fun k => model.homogeneousHistoryKernel k)
    0 t (fun _ : Finset.Iic 0 => start)

end ECRuntimeMOCO
