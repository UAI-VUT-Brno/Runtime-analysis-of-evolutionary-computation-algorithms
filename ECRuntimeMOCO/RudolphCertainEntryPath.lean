import ECRuntimeMOCO.RudolphEverHitFailureMass

/-!
# C1 / Rudolph (1996), Stage 584: certain-entry endpoint case

For a proper probability path measure with correct marginal laws,
absorbing target and unit entry probability from every non-target state,
entry occurs with probability one already by time one. This checks the
boundary case delta = 1 of the general geometric path-hitting argument.
The harder strict delta between zero and one remains to be completed.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The full path visits the target almost surely under an absorbing
kernel whose target-entry probability is one from every state. -/
theorem MarkovTargetKernel.path_ever_hit_eq_one_of_certain_entry
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      model.kernel x model.target = 1)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hprob : IsProbabilityMeasure pathLaw)
    (hmarginal : ∀ t : Nat,
      pathLaw {path | path t ∈ model.target} =
        model.iteratedLaw (Measure.dirac start) t model.target) :
    pathLaw (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target) = 1 := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hbound := model.path_ever_hit_ge_geometric
    (1 : ENNReal) habs (by intro x hx; rw [hentry x hx])
    start pathLaw hmarginal 1
  have hlower : (1 : ENNReal) ≤ pathLaw (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target) := by
    simpa using hbound
  exact le_antisymm (by
    calc
      pathLaw (EverVisits
          (fun (path : Nat → State) (i : Nat) => path i) model.target) ≤
        pathLaw Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ) hlower

end ECRuntimeMOCO
