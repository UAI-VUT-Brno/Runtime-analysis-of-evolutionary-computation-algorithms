import ECRuntimeMOCO.RudolphEverHitProbability

/-!
# C1 / Rudolph (1996), Stage 579: measurable ever-hit survival

Under measurable target marginals and a genuine probability path law, the
event of never visiting the target is measurable. Its mass is bounded at
every horizon by the complement of the geometric ever-hit lower envelope.
This does not assume independent path coordinates or absorption of sample
paths. Proving the bound tends to zero is the next analytic obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The full-path event of visiting the measurable target at least once
is measurable in the canonical countable product sigma algebra. -/
theorem MarkovTargetKernel.path_ever_hit_measurable
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) :
    MeasurableSet (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target) := by
  have heq : EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target =
      ⋃ t : Nat, {path : Nat → State | path t ∈ model.target} := by
    ext path
    simp only [EverVisits, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion (fun t =>
    model.target_measurable.preimage (measurable_pi_apply t))

/-- The actual never-hit event has a horizon-uniform decreasing upper
envelope inherited from the geometric marginal bound. The nested
subtractions preserve exact ENNReal arithmetic, even at boundary values. -/
theorem MarkovTargetKernel.path_never_hit_le_geometric_complement
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hprob : IsProbabilityMeasure pathLaw)
    (hmarginal : ∀ t : Nat,
      pathLaw {path | path t ∈ model.target} =
        model.iteratedLaw (Measure.dirac start) t model.target)
    (t : Nat) :
    pathLaw (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target)ᶜ ≤
      1 - (1 - (1 - delta) ^ t) := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hhit := model.path_ever_hit_ge_geometric
    delta habs hentry start pathLaw hmarginal t
  calc
    pathLaw (EverVisits
        (fun (path : Nat → State) (i : Nat) => path i) model.target)ᶜ =
        1 - pathLaw (EverVisits
          (fun (path : Nat → State) (i : Nat) => path i) model.target) :=
      prob_compl_eq_one_sub (model.path_ever_hit_measurable)
    _ ≤ 1 - (1 - (1 - delta) ^ t) := tsub_le_tsub_left hhit 1

end ECRuntimeMOCO
