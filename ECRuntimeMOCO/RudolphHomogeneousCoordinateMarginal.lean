import ECRuntimeMOCO.RudolphTimeZeroPrefixLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
C1 B2, mathematical pass: An arbitrary coordinate of the homogeneous
Ionescu–Tulcea *time-zero kernel* is the corresponding coordinate of its
partial trajectory law. The underlying state may be a general measurable
space; neither finiteness nor point-mass enumeration is assumed.

Lean pass: compose the certified exact prefix law with its last-coordinate
projection. Open next: identify this kernel-started law with the source's
`trajMeasure (dirac start)` and then with the recursively iterated law.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

theorem MarkovTargetKernel.homogeneousKernel_coordinateMarginal
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryKernel (fun _ : Finset.Iic 0 => start)) =
    Measure.map
      (fun history : (i : Finset.Iic t) → State =>
        history ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
      ((Kernel.partialTraj (X := fun _ : Nat => State)
        (fun k => model.homogeneousHistoryKernel k) 0 t)
        (fun _ : Finset.Iic 0 => start)) := by
  have hrestr : Measurable
      (Preorder.frestrictLe t : (Nat → State) → ((i : Finset.Iic t) → State)) := by
    fun_prop
  have hcoord : Measurable
      (fun history : (i : Finset.Iic t) → State =>
        history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hcompose :
      (fun path : Nat → State => path t) =
      (fun history : (i : Finset.Iic t) → State =>
        history ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe t := by
    funext path
    simp [Preorder.frestrictLe_apply]
  rw [hcompose, ← Measure.map_map hcoord hrestr]
  rw [model.homogeneousTrajectoryKernel_start_prefix start t]

end ECRuntimeMOCO
