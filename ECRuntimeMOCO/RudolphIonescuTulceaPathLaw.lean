import ECRuntimeMOCO.RudolphPathEventuallyAbsorbed
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# C1 / Stage 609: construction of a normalized infinite trajectory law

Mathlib's Ionescu--Tulcea `ProbabilityTheory.Kernel.trajMeasure` constructs
a genuine probability measure on an infinite path space from a normalized
initial law and an adapted family of probability kernels. This removes
"a path law exists" as a purely external requirement at the generic
history-kernel level. The remaining source-faithful bridge must instantiate
the adapted kernels with Rudolph's homogeneous Markov kernel and prove the
iterated-kernel marginal and path-absorption identities.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The trajectory distribution determined by a deterministic initial
state and time-dependent history kernels, using Mathlib's genuine
Ionescu--Tulcea probability measure rather than a postulated path law. -/
noncomputable def rudolphHistoryTrajectoryLaw
    {State : Type*} [MeasurableSpace State]
    (start : State)
    (step : (t : Nat) → ProbabilityTheory.Kernel
      ((i : (Finset.Iic t)) → State) State)
    [∀ t, ProbabilityTheory.IsMarkovKernel (step t)] :
    Measure (Nat → State) :=
  ProbabilityTheory.Kernel.trajMeasure (Measure.dirac start) step

/-- The constructed infinite-trajectory law has total mass one. -/
theorem rudolphHistoryTrajectoryLaw_probability
    {State : Type*} [MeasurableSpace State]
    (start : State)
    (step : (t : Nat) → ProbabilityTheory.Kernel
      ((i : (Finset.Iic t)) → State) State)
    [∀ t, ProbabilityTheory.IsMarkovKernel (step t)] :
    IsProbabilityMeasure (rudolphHistoryTrajectoryLaw start step) := by
  unfold rudolphHistoryTrajectoryLaw
  infer_instance

end ECRuntimeMOCO
