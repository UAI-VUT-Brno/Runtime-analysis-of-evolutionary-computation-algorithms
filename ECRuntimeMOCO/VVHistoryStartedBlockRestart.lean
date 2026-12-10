import ECRuntimeMOCO.VVHistoryStartedFiniteBlock
import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj

/-!
# M1-B4c — Chapman–Kolmogorov restart for genuine VV observation blocks

Pass A. The certified history-started joint block law now identifies every
finite continuation of the actual VV transition matrix with Mathlib's
Ionescu–Tulcea partial trajectory. Applying the standard partial-trajectory
composition theorem shows that an observed block can be restarted at its
last history without resampling the past. This is a JOINT finite-block
identity of the actual Markov observation model, not an independence claim.

To finish the published archive convergence proof one must still identify
the *conditional* future-block law under the time-zero trajectory measure,
apply a history-uniform irreducible hitting minorant, and prove that the
nondominated archive retains every discovered Pareto vector.

Pass B. Reuse the certified history-started block theorem, the explicitly
measurable `Preorder.frestrictLe`, `Kernel.map_apply`, and Mathlib's
`Kernel.partialTraj_comp_partialTraj`; do not replace the VV transition.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The original VV history-started kernels obey the exact finite-block
restart/Chapman–Kolmogorov identity at every pair of block boundaries. -/
theorem vvHistoryStarted_block_restart
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t m r : Nat) :
    ((vvTimeIndexedHistoryKernel P hP (t + m)).map
        (Preorder.frestrictLe ((t + m) + r))).comp
      ((vvTimeIndexedHistoryKernel P hP t).map
        (Preorder.frestrictLe (t + m))) =
    (vvTimeIndexedHistoryKernel P hP t).map
      (Preorder.frestrictLe ((t + m) + r)) := by
  letI : ∀ s, IsMarkovKernel (ECRuntime.transitionHistoryKernel P hP s) :=
    fun _ => inferInstance
  have hfirst :
      (vvTimeIndexedHistoryKernel P hP t).map
        (Preorder.frestrictLe (t + m)) =
        Kernel.partialTraj (X := fun _ : Nat => State)
          (fun s => ECRuntime.transitionHistoryKernel P hP s) t (t + m) := by
    apply Kernel.ext
    intro history
    rw [Kernel.map_apply (vvTimeIndexedHistoryKernel P hP t)
      (Preorder.measurable_frestrictLe (t + m)) history]
    exact vvHistoryStarted_finiteBlock_joint_law P hP t m history
  have hsecond :
      (vvTimeIndexedHistoryKernel P hP (t + m)).map
        (Preorder.frestrictLe ((t + m) + r)) =
        Kernel.partialTraj (X := fun _ : Nat => State)
          (fun s => ECRuntime.transitionHistoryKernel P hP s)
          (t + m) ((t + m) + r) := by
    apply Kernel.ext
    intro history
    rw [Kernel.map_apply (vvTimeIndexedHistoryKernel P hP (t + m))
      (Preorder.measurable_frestrictLe ((t + m) + r)) history]
    exact vvHistoryStarted_finiteBlock_joint_law P hP (t + m) r history
  have hwhole :
      (vvTimeIndexedHistoryKernel P hP t).map
        (Preorder.frestrictLe ((t + m) + r)) =
        Kernel.partialTraj (X := fun _ : Nat => State)
          (fun s => ECRuntime.transitionHistoryKernel P hP s)
          t ((t + m) + r) := by
    apply Kernel.ext
    intro history
    rw [Kernel.map_apply (vvTimeIndexedHistoryKernel P hP t)
      (Preorder.measurable_frestrictLe ((t + m) + r)) history]
    -- `partialTraj` has a dependent time index. Normalize the *goal*
    -- before applying the already certified block identity, rather than
    -- relying on `simpa` to transport two differently parenthesized bounds.
    rw [Nat.add_assoc t m r]
    exact vvHistoryStarted_finiteBlock_joint_law P hP t (m + r) history
  rw [hfirst, hsecond, hwhole]
  exact Kernel.partialTraj_comp_partialTraj
    (X := fun _ : Nat => State)
    (κ := fun s => ECRuntime.transitionHistoryKernel P hP s)
    (Nat.le_add_right t m) (Nat.le_add_right (t + m) r)

end ECRuntimeMOCO
