import ECRuntimeMOCO.RudolphPositiveEntryAlmostSure

/-!
# C1, Stage 599: genuine finite-horizon first-hit survival probability

Unlike the ever-hit event, the finite-window hit event records the first
N time coordinates on the actual trajectory space. Correct Markov
marginals and an absorbing target give a geometric upper bound on the
probability of failing to hit the target by N, without independence
of time coordinates and without equating unabsorbed paths to occupancy.
General-state trajectory-law existence remains separate.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The actual N-window hitting event is measurable in the countable
product sigma algebra whenever the target itself is measurable. -/
theorem MarkovTargetKernel.path_window_hit_measurable
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (N : Nat) :
    MeasurableSet (VisitsWithin
      (fun (path : Nat → State) (i : Nat) => path i) model.target N) := by
  have heq : VisitsWithin
      (fun (path : Nat → State) (i : Nat) => path i) model.target N =
      ⋃ i : Fin (N + 1), {path : Nat → State | path i.val ∈ model.target} := by
    ext path
    simp only [VisitsWithin, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hhit⟩
      exact ⟨⟨i, by omega⟩, hhit⟩
    · rintro ⟨i, hhit⟩
      exact ⟨i.val, by omega, hhit⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun i =>
    model.target_measurable.preimage (measurable_pi_apply i.val))

/-- The probability of not hitting an absorbing target during the first
N transitions is at most the N-th power of the failure factor. -/
theorem MarkovTargetKernel.path_window_failure_le_geometric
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
    (N : Nat) :
    pathLaw (VisitsWithin
      (fun (path : Nat → State) (i : Nat) => path i) model.target N)ᶜ ≤
        (1 - delta) ^ N := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hhit := model.path_window_hit_ge_geometric
    delta habs hentry start pathLaw hmarginal N
  have hpow : (1 - delta) ^ N ≤ (1 : ENNReal) :=
    pow_le_one₀ (bot_le : (0 : ENNReal) ≤ 1 - delta) (tsub_le_self)
  calc
    pathLaw (VisitsWithin
        (fun (path : Nat → State) (i : Nat) => path i) model.target N)ᶜ =
      1 - pathLaw (VisitsWithin
        (fun (path : Nat → State) (i : Nat) => path i) model.target N) :=
      prob_compl_eq_one_sub (model.path_window_hit_measurable N)
    _ ≤ 1 - (1 - (1 - delta) ^ N) := tsub_le_tsub_left hhit 1
    _ = (1 - delta) ^ N := ENNReal.sub_sub_cancel (by simp) hpow

end ECRuntimeMOCO
