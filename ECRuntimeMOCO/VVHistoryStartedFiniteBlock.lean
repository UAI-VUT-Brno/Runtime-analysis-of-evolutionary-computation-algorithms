import ECRuntimeMOCO.VVTimeIndexedConditionalKernel
import ECRuntimeMOCO.VVActualConditionalNextState
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# M1-B4b — joint future finite-block law of the original VV process

Pass A. The certified B4a regular conditional *one-step* identity is not
sufficient to multiply unconditional hit probabilities across blocks. For
any observed prefix up to t, the actual time-indexed history kernel must
give the correct JOINT law of the next m observations. Mathlib's genuine
Ionescu--Tulcea `traj_map_frestrictLe_apply` identifies this as the finite
`partialTraj` kernel, with all state dependence retained. This theorem is
needed before proving a history-uniform block hit minorant and a geometric
block survival bound. No independent-sampling assumption is introduced.

Pass B. Reuse the certified original `vvTimeIndexedHistoryKernel`, not a
new transition model. The full conditional identification of the actual
path with this restarted kernel and window minorization remain critical.
HPC compilation/type/axiom audit pending.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Given an arbitrary genuine VV history at t, the finite joint law of
observations up to t+m under the original history-started Markov kernel is
exactly Mathlib's compositional partial-trajectory law. -/
theorem vvHistoryStarted_finiteBlock_joint_law
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (t m : Nat) (history : (i : Finset.Iic t) → State) :
    Measure.map (Preorder.frestrictLe (t + m))
      ((vvTimeIndexedHistoryKernel P hP t) history) =
      (Kernel.partialTraj (X := fun _ : Nat => State)
        (fun s => ECRuntime.transitionHistoryKernel P hP s) t (t + m)) history := by
  letI : ∀ s, IsMarkovKernel (ECRuntime.transitionHistoryKernel P hP s) :=
    fun _ => inferInstance
  unfold vvTimeIndexedHistoryKernel
  exact Kernel.traj_map_frestrictLe_apply
    (X := fun _ : Nat => State)
    (κ := fun s => ECRuntime.transitionHistoryKernel P hP s)
    t (t + m) history

end ECRuntimeMOCO
