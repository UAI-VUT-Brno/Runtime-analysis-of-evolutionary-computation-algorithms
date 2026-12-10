import ECRuntimeMOCO.VVTimeIndexedConditionalKernel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# M1 — time-zero observation law, every finite prefix

Pass A. The actual finite observation path is *defined* by the normalized
Markov transition matrix via Mathlib's Ionescu–Tulcea `traj` kernel. Its
restriction to Iic t therefore has exactly the `partialTraj` joint law.
This is a statement about the **same time-zero process**, not a separately
restarted kernel at t. It supplies the finite-cylinder side of M1-B2.

Pass B. Reuse `Kernel.traj_map_frestrictLe_apply` instead of reimplementing
Kolmogorov consistency. Still open: identify single-coordinate marginals
with iterates of the matrix and prove conditional block contraction.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Every finite prefix of the *original* VV observation measure is the
actual iterated-history kernel, including periodic finite chains. -/
theorem vvFiniteObservationPathLaw_prefix
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (Preorder.frestrictLe t)
      (vvFiniteObservationPathLaw P hP start) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
        (ECRuntime.transitionInitialHistory start) := by
  change Measure.map (Preorder.frestrictLe t)
      ((ECRuntime.transitionTrajectoryKernel P hP)
        (ECRuntime.transitionInitialHistory start)) = _
  unfold ECRuntime.transitionTrajectoryKernel
  exact Kernel.traj_map_frestrictLe_apply
    (X := fun _ : Nat => State)
    (κ := fun k => ECRuntime.transitionHistoryKernel P hP k)
    0 t (ECRuntime.transitionInitialHistory start)

end ECRuntimeMOCO
