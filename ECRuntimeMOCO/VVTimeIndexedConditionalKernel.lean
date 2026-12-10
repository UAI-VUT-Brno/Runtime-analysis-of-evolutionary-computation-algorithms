import ECRuntimeMOCO.VVFiniteObservationProcess
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# M1 B2: actual finite Markov observations, any time-indexed history

Pass A: The Mathlib Ionescu--Tulcea `Kernel.traj` construction can start
from a fixed history ending at any t, not just the initial observation.
`Kernel.map_traj_succ_self` shows that the conditional (t+1) coordinate
is exactly the original finite stochastic transition row at the t-th
history coordinate. This is valid for periodic irreducible chains and does
not assume fresh independent observations. To finish M1-B2, connect these
history-started conditional kernels with the original time-zero
`vvFiniteObservationPathLaw` through `traj_comp_partialTraj`.

Pass B: Reuse the certified ECRuntime finite-state kernel adapter and
Mathlib's trajectory-coordinate theorem. Neither the global all-time
marginal nor block contraction is claimed by this candidate.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

noncomputable def vvTimeIndexedHistoryKernel
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t : Nat) :
    Kernel ((i : Finset.Iic t) → State) (Nat → State) :=
  Kernel.traj (X := fun _ : Nat => State)
    (fun k => ECRuntime.transitionHistoryKernel P hP k) t

/-- At EVERY t, the next coordinate of the genuine history-started
trajectory kernel is the actual transition row, not a proxy kernel. -/
theorem vvTimeIndexedHistoryKernel_map_next
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t : Nat) :
    (vvTimeIndexedHistoryKernel P hP t).map
      (fun path : Nat → State => path (t + 1)) =
      ECRuntime.transitionHistoryKernel P hP t := by
  unfold vvTimeIndexedHistoryKernel
  simpa using (Kernel.map_traj_succ_self
    (X := fun _ : Nat => State)
    (κ := fun k => ECRuntime.transitionHistoryKernel P hP k)
    (a := t))

/-- The last recorded observation determines the entire next-state law. -/
theorem vvTimeIndexedHistoryKernel_next_row
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    ((vvTimeIndexedHistoryKernel P hP t).map
      (fun path : Nat → State => path (t + 1))) history =
      ECRuntime.transitionKernel P hP
        (ECRuntime.transitionHistoryLast t history) := by
  rw [vvTimeIndexedHistoryKernel_map_next]
  rfl

end ECRuntimeMOCO
