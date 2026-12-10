import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Deterministic start of the *actual* Ionescu--Tulcea trajectory

The time-zero coordinate of a trajectory constructed by `Kernel.traj` is
its supplied time-zero history.  This is the indispensable base case of
the all-time state-marginal induction in M1 and C1.  It works on an arbitrary
measurable space: no discrete approximation and no alternative path law.

Use the exact Mathlib projective-family identity at `t = 0`, followed by
`partialTraj_self` and the Dirac identity kernel.  In particular, this
proof does not posit a process-level marginal as an additional hypothesis.
-/
open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Time-zero state law of the genuine, deterministic-start trajectory. -/
theorem homogeneous_traj_start_timeZero
    {State : Type*} [MeasurableSpace State]
    (step : (t : Nat) → Kernel ((i : Finset.Iic t) → State) State)
    [∀ t, IsMarkovKernel (step t)] (start : State) :
    Measure.map (fun path : Nat → State => path 0)
      ((Kernel.traj (X := fun _ : Nat => State) step 0)
        (fun _ : Finset.Iic 0 => start)) = Measure.dirac start := by
  let last0 : ((i : Finset.Iic 0) → State) → State :=
    fun history => history ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hlast : Measurable last0 := measurable_pi_apply _
  have hprefix :
      Measure.map (Preorder.frestrictLe 0)
        ((Kernel.traj (X := fun _ : Nat => State) step 0)
          (fun _ : Finset.Iic 0 => start)) =
      Measure.dirac (fun _ : Finset.Iic 0 => start) := by
    simpa only [Kernel.partialTraj_self, Kernel.id_apply] using
      (Kernel.traj_map_frestrictLe_apply
        (X := fun _ : Nat => State) (κ := step)
        0 0 (fun _ : Finset.Iic 0 => start))
  calc
    Measure.map (fun path : Nat → State => path 0)
        ((Kernel.traj (X := fun _ : Nat => State) step 0)
          (fun _ : Finset.Iic 0 => start)) =
      Measure.map last0
        (Measure.map (Preorder.frestrictLe 0)
          ((Kernel.traj (X := fun _ : Nat => State) step 0)
            (fun _ : Finset.Iic 0 => start))) := by
        rw [Measure.map_map hlast (by fun_prop)]
        rfl
    _ = Measure.map last0
        (Measure.dirac (fun _ : Finset.Iic 0 => start)) := by rw [hprefix]
    _ = Measure.dirac start := by
      rw [Measure.map_dirac' hlast]

end ECRuntimeMOCO
