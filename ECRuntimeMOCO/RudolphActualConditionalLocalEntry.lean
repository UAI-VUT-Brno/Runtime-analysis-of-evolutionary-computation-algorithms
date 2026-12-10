import ECRuntimeMOCO.RudolphActualConditionalNextState

/-!
# C1-B4c — localized conditional entry on the actual general-state path

Pass A. The certified conditional next-state law transports each
model.kernel transition row to the *actual* homogeneous Ionescu--Tulcea
trajectory, a.e. on observed histories. If an accessibility inequality is
known only on a specified accessible set of current states (rather than on
all states), it remains valid conditionally on every history whose last
state lies in that set. No unconditional uniform-entry assumption is
introduced. This permits later source-style local accessibility/minorization
arguments, rather than silently strengthening Rudolph's hypotheses.

The original EP population kernel has still NOT been identified with this
abstract model; that source correspondence is a separate critical step.

Pass B. Use the Proof106-certified conditional law and Mathlib's `Filter`
a.e. event rewriting. Candidate pending HPC.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Actual-path next-step conditional target probability respects the
entry lower bound on an arbitrary subset of accessible current states.
The conclusion makes no assertion on histories outside that subset. -/
theorem MarkovTargetKernel.actual_conditional_local_target_entry_ae
    {State : Type*} [MeasurableSpace State]
    [StandardBorelSpace State] [Nonempty State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat)
    (accessible : Set State) (delta : ENNReal)
    (hentry : ∀ x ∈ accessible, delta ≤ model.kernel x model.target) :
    ∀ᵐ history ∂Measure.map (Preorder.frestrictLe t)
        (model.homogeneousTrajectoryLaw start),
      history ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ accessible →
        delta ≤ ProbabilityTheory.condDistrib
          (fun path : Nat → State => path (t + 1))
          (Preorder.frestrictLe t)
          (model.homogeneousTrajectoryLaw start) history model.target := by
  filter_upwards [model.actual_homogeneous_condDistrib_next_ae start t]
    with history hconditional
  intro hcurrent
  rw [hconditional, model.homogeneousHistoryKernel_apply]
  exact hentry _ hcurrent

end ECRuntimeMOCO
