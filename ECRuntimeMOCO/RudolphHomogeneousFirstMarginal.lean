import ECRuntimeMOCO.RudolphHomogeneousSurvivalMinorant
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# C1 / Stage 654: the genuine one-step homogeneous Markov marginal

Besides the path measure of Stage 639, Mathlib constructs a Markov *kernel*
from an explicitly supplied time-zero history to the entire path. The
`Kernel.map_traj_succ_self` theorem identifies its time-one marginal with
Rudolph's actual homogeneous history kernel. This supplies an exact first
marginal without assuming an abstract marginal-identification hypothesis.
Equality with the `trajMeasure (dirac start)` representation, followed by
all-time marginal induction and pathwise absorption, remains open.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Homogeneous Ionescu--Tulcea trajectory kernel parameterized by its
actual initial history, rather than a separately postulated path law. -/
noncomputable def MarkovTargetKernel.homogeneousTrajectoryKernel
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) :
    Kernel ((i : Finset.Iic 0) → State) (Nat → State) := by
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  exact Kernel.traj (X := fun _ : Nat => State)
    (fun t => model.homogeneousHistoryKernel t) 0

/-- The history-started infinite trajectory kernel remains Markov. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_markov
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) :
    IsMarkovKernel model.homogeneousTrajectoryKernel := by
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  unfold MarkovTargetKernel.homogeneousTrajectoryKernel
  infer_instance

/-- The time-one path-coordinate law is *exactly* the genuine original
homogeneous history kernel, by Mathlib's trajectory-marginal theorem. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_map_next
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) :
    model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1) =
      model.homogeneousHistoryKernel 0 := by
  letI : ∀ t, IsMarkovKernel (model.homogeneousHistoryKernel t) :=
    fun t => model.homogeneousHistoryKernel_markov t
  unfold MarkovTargetKernel.homogeneousTrajectoryKernel
  simpa using
    (Kernel.map_traj_succ_self
      (X := fun _ : Nat => State)
      (κ := fun t => model.homogeneousHistoryKernel t)
      (a := 0))

/-- For a deterministic starting state, the one-step marginal is precisely
the source Markov transition, without any finite-state assumption. -/
theorem MarkovTargetKernel.homogeneousTrajectoryKernel_start_next
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) :
    (model.homogeneousTrajectoryKernel.map
      (fun path : Nat → State => path 1))
        (fun _ : Finset.Iic 0 => start) = model.kernel start := by
  rw [model.homogeneousTrajectoryKernel_map_next]
  simpa using model.homogeneousHistoryKernel_apply 0
    (fun _ : Finset.Iic 0 => start)

end ECRuntimeMOCO
