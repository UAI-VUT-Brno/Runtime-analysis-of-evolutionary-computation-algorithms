import ECRuntimeMOCO.VVActualCoordinateMarginal
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
M1 B2, Pass A. The original finite observation law is the deterministic-start
instance of Mathlib's Ionescu--Tulcea trajMeasure. This is a genuine
*whole-path* identity, not just a selected cylinder or coordinate equality.
It lets subsequent work use the same path measure for the kernel-power
marginal induction and block-restart survival calculation.

Pass B. Reuse Mathlib's definition of trajMeasure as a bind of traj 0;
Dirac evaluation and the measurable-equivalence between a time-zero history
and one state do the remaining work. No separate observation kernel.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Identify the actual VV finite-state path law with the original
Dirac-initial Ionescu--Tulcea construction, for the same kernel. -/
theorem vvFiniteObservationPathLaw_eq_trajMeasure
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) :
    vvFiniteObservationPathLaw P hP start =
      Kernel.trajMeasure (Measure.dirac start)
        (fun t => ECRuntime.transitionHistoryKernel P hP t) := by
  classical
  change (Kernel.traj (X := fun _ : Nat => State)
      (fun t => ECRuntime.transitionHistoryKernel P hP t) 0)
      (ECRuntime.transitionInitialHistory start) = _
  unfold Kernel.trajMeasure
  rw [Measure.map_dirac']
  · rw [Measure.dirac_bind]
    · congr 1
    · exact (Kernel.traj (X := fun _ : Nat => State)
        (fun t => ECRuntime.transitionHistoryKernel P hP t) 0).measurable
  · exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => State)).symm.measurable

end ECRuntimeMOCO
