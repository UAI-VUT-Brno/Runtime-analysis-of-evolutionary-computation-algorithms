import ECRuntimeMOCO.RudolphIonescuTulceaPathLaw
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# C1 / Stage 639: construct a homogeneous general-state Markov path law

Rudolph's normalized measurable *homogeneous* state kernel can now be
turned into the adapted history kernel required by Mathlib's
Ionescu--Tulcea theorem.  Its next-state law depends only on the last
history coordinate, not the entire history, and the resulting trajectory
measure is a genuine probability measure for every deterministic start.
This does not yet identify every time marginal with `iteratedLaw` or prove
pathwise absorption; those are explicit subsequent obligations.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- The source kernel lifted to finite histories by projection onto their
last state, using Mathlib's measurable kernel `comap`. -/
noncomputable def MarkovTargetKernel.homogeneousHistoryKernel
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat) :
    Kernel ((i : Finset.Iic t) → State) State :=
  let last : Finset.Iic t := ⟨t, Finset.mem_Iic.mpr (le_refl t)⟩
  model.kernel.comap
    (fun history : ((i : Finset.Iic t) → State) => history last)
    (measurable_pi_apply last)

/-- The lifted history kernel is exactly the source Markov transition
from the last observed state: no new probability model is introduced. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_apply
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    model.homogeneousHistoryKernel t history =
      model.kernel (history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  unfold MarkovTargetKernel.homogeneousHistoryKernel
  exact Kernel.comap_apply (model.kernel)
    (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr (le_refl t)⟩ : Finset.Iic t)) history

/-- Every history-conditioned transition remains a Markov kernel. -/
theorem MarkovTargetKernel.homogeneousHistoryKernel_markov
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (t : Nat) :
    IsMarkovKernel (model.homogeneousHistoryKernel t) := by
  letI : IsMarkovKernel model.kernel := model.isMarkov
  unfold MarkovTargetKernel.homogeneousHistoryKernel
  infer_instance

/-- Genuine infinite path law for the general-state homogeneous kernel
using Mathlib's Ionescu--Tulcea construction. -/
noncomputable def MarkovTargetKernel.homogeneousTrajectoryLaw
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) :
    Measure (Nat → State) := by
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  exact rudolphHistoryTrajectoryLaw start
    (fun t => model.homogeneousHistoryKernel t)

/-- The homogeneous path law is normalized without postulating a
probability measure or requiring finiteness of the state space. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_probability
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) :
    IsProbabilityMeasure (model.homogeneousTrajectoryLaw start) := by
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  unfold MarkovTargetKernel.homogeneousTrajectoryLaw
  exact rudolphHistoryTrajectoryLaw_probability start
    (fun t => model.homogeneousHistoryKernel t)

end ECRuntimeMOCO
