import ECRuntimeMOCO.RudolphHomogeneousTrajectoryLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# C1-B4b — conditional next-state distribution on the original path

Pass A. Apply Mathlib's regular conditional Ionescu--Tulcea law to the
original MarkovTargetKernel trajectory. It establishes that, conditioned
on the observed past, the *real trajectory's* next state follows the
same homogeneous kernel, evaluated at the last past state. This does
NOT prove that the source paper's evolutionary algorithm has that kernel,
nor that its transition satisfies uniform entry and absorption. It is
needed to replace overly strong global minorization by a justified
conditional/local hypothesis in the source correspondence.

Pass B. `Kernel.condDistrib_trajMeasure`, the certified original
homogeneous-history kernel, and its original `rudolphHistoryTrajectoryLaw`
constructor. Standard Borel assumption is explicit. HPC-unverified.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Normalize the *actual* homogeneous path law at the declaration level,
so Mathlib can elaborate `condDistrib` before entering the proof. -/
instance instRudolphActualConditionalProbability {State : Type*}
    [MeasurableSpace State] (model : MarkovTargetKernel State)
    (start : State) :
    IsProbabilityMeasure (model.homogeneousTrajectoryLaw start) :=
  model.homogeneousTrajectoryLaw_probability start

set_option maxHeartbeats 800000
/-- The original general-state trajectory's conditional next-state law is
its own homogeneous history kernel, almost surely for each observed past. -/
theorem MarkovTargetKernel.actual_homogeneous_condDistrib_next_ae
    {State : Type*} [MeasurableSpace State]
    [StandardBorelSpace State] [Nonempty State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    (fun history => ProbabilityTheory.condDistrib
      (fun path : Nat → State => path (t + 1))
      (Preorder.frestrictLe t)
      (model.homogeneousTrajectoryLaw start) history) =ᵐ[
      Measure.map (Preorder.frestrictLe t)
        (model.homogeneousTrajectoryLaw start)]
      (fun history => model.homogeneousHistoryKernel t history) := by
  letI : ∀ s, IsMarkovKernel (model.homogeneousHistoryKernel s) :=
    fun s => model.homogeneousHistoryKernel_markov s
  -- Fix every dependent index type before elaborating the Mathlib lemma.
  -- `homogeneousTrajectoryLaw` unfolds to this exact Dirac-started
  -- Ionescu--Tulcea measure, with no transfer to a surrogate process.
  have htraj := Kernel.condDistrib_trajMeasure
    (X := fun _ : Nat => State)
    (μ₀ := Measure.dirac start)
    (κ := fun s => model.homogeneousHistoryKernel s)
    (a := t)
  simpa only [MarkovTargetKernel.homogeneousTrajectoryLaw,
    rudolphHistoryTrajectoryLaw] using htraj

end ECRuntimeMOCO
