import ECRuntimeMOCO.RudolphActualConditionalLocalEntry

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    [StandardBorelSpace State] [Nonempty State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (start : State) (t : Nat) (accessible : Set State) (delta : ENNReal)
    (hentry : ∀ x ∈ accessible, delta ≤ model.kernel x model.target) :
    ∀ᵐ history ∂Measure.map (Preorder.frestrictLe t)
        (model.homogeneousTrajectoryLaw start),
      history ⟨t, Finset.mem_Iic.mpr le_rfl⟩ ∈ accessible →
        delta ≤ ProbabilityTheory.condDistrib
          (fun path : Nat → State => path (t + 1))
          (Preorder.frestrictLe t)
          (model.homogeneousTrajectoryLaw start) history model.target :=
  model.actual_conditional_local_target_entry_ae start t accessible delta hentry
end ECRuntimeMOCOTest
