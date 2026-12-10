import ECRuntimeMOCO.RudolphHomogeneousCoordinateMarginal
import ECRuntimeMOCO.RudolphHomogeneousTrajectoryLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
C1 B2, Pass A. The homogeneous path law built from Rudolph's adapted
history kernels must be IDENTIFIED with the history-started trajectory
kernel, not merely assigned matching one-time marginals. Mathlib defines
trajMeasure by binding traj 0 against an initial Dirac measure. This
allows a full-path bridge on arbitrary measurable state spaces.

Pass B. Use Mathlib's trajMeasure, dirac_bind and map_dirac. The next
critical obligation is its full-coordinate iterated-law recurrence, not
another independent process.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Exact identification of the source Dirac-initial infinite trajectory
measure and the existing homogeneous history-started kernel. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_eq_kernelStart
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) :
    model.homogeneousTrajectoryLaw start =
      model.homogeneousTrajectoryKernel
        (fun _ : Finset.Iic 0 => start) := by
  classical
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  -- Unfold the two lightweight wrappers first: the previous `change` forced
  -- elaboration of a large dependent `trajMeasure` under a local instance.
  unfold MarkovTargetKernel.homogeneousTrajectoryLaw
    rudolphHistoryTrajectoryLaw
  unfold Kernel.trajMeasure
  rw [Measure.map_dirac']
  · rw [Measure.dirac_bind]
    · congr 1
    · exact (Kernel.traj (X := fun _ : Nat => State)
        (fun t => model.homogeneousHistoryKernel t) 0).measurable
  · exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => State)).symm.measurable

end ECRuntimeMOCO
