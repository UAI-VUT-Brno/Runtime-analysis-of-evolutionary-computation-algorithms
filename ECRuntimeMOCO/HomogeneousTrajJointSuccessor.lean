import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
Shared M1/C1 critical-path candidate: factor the *same* Ionescu-Tulcea
trajectory into its history through t and the actual next state. This is
the joint law needed to derive true Markov marginal recursion; no
independence of time blocks, no new probability model, and no aperiodicity.
Mathlib's `Kernel.partialTraj_compProd_eq_map_traj` does all measure work.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Joint history/next-state law under the original history-adapted
Ionescu-Tulcea trajectory, for arbitrary measurable state spaces. -/
theorem homogeneousTraj_jointSuccessor
    {State : Type*} [MeasurableSpace State]
    (kernel : (t : Nat) → Kernel ((i : Finset.Iic t) → State) State)
    [∀ t, IsMarkovKernel (kernel t)]
    (start : (i : Finset.Iic 0) → State) (t : Nat) :
    Measure.map (fun path : Nat → State =>
        (Preorder.frestrictLe t path, path (t + 1)))
      ((Kernel.traj (X := fun _ : Nat => State) kernel 0) start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State) kernel 0 t)
      start).compProd (kernel t) := by
  exact (Kernel.partialTraj_compProd_eq_map_traj
    (X := fun _ : Nat => State) (κ := kernel)
    (a := 0) (b := t) (hab := Nat.zero_le t) (x₀ := start)).symm

end ECRuntimeMOCO
