import ECRuntimeMOCO.RudolphPointStartedSurvival
import ECRuntimeMOCO.RudolphIonescuTulceaPathLaw

/-!
# C1 / Stage 629: path-level prefix survival from kernel marginals

A probability bound for the state at time t controls the stronger event
of staying outside the target at all times up to t. This stage transfers
the certified Markov-kernel geometric tail to a genuine path event using
only the correct outside-target marginal identity. It does not confuse a
one-time occupancy probability with the probability of ever visiting.
The identification of the homogeneous Ionescu--Tulcea path marginals is
still an explicit source-paper obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Nonvisit during the entire prefix is bounded by the geometric
outside-target state marginal at the prefix endpoint. -/
theorem MarkovTargetKernel.path_prefix_avoid_le_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hmarginal : ∀ t : Nat,
      pathLaw {path : Nat → State | path t ∈ model.targetᶜ} =
        model.iteratedLaw (Measure.dirac start) t model.targetᶜ)
    (t : Nat) :
    pathLaw {path : Nat → State |
      ∀ s : Nat, s ≤ t → path s ∉ model.target} ≤
      (1 - delta) ^ t := by
  calc
    pathLaw {path : Nat → State |
      ∀ s : Nat, s ≤ t → path s ∉ model.target} ≤
      pathLaw {path : Nat → State | path t ∈ model.targetᶜ} := by
      apply measure_mono
      intro path hpath
      exact hpath t (le_refl t)
    _ = model.iteratedLaw (Measure.dirac start) t model.targetᶜ :=
      hmarginal t
    _ ≤ (1 - delta) ^ t :=
      model.dirac_survival_le_geometric delta habs hentry start t

/-- Under a proper positive entry minorant, the event of never hitting
an absorbing target has zero mass under the genuine marginal-compatible
path law. Unlike independent trial models, this uses only the Markov-law
marginals and a path-event inclusion. -/
theorem MarkovTargetKernel.path_never_hit_measure_zero_of_marginals
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target →
      model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hmarginal : ∀ t : Nat,
      pathLaw {path : Nat → State | path t ∈ model.targetᶜ} =
        model.iteratedLaw (Measure.dirac start) t model.targetᶜ) :
    pathLaw {path : Nat → State |
      ∀ t : Nat, path t ∉ model.target} = 0 := by
  have hcontract : 1 - delta < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hdelta)
  apply ENNReal.eq_zero_of_le_mul_pow (ε := (1 : NNReal)) hcontract
  intro t
  calc
    pathLaw {path : Nat → State |
      ∀ s : Nat, path s ∉ model.target} ≤
      pathLaw {path : Nat → State |
        ∀ s : Nat, s ≤ t → path s ∉ model.target} := by
      apply measure_mono
      intro path hnever s _
      exact hnever s
    _ ≤ (1 - delta) ^ t :=
      model.path_prefix_avoid_le_geometric delta habs hentry
        start pathLaw hmarginal t
    _ = ((1 : NNReal) : ENNReal) * (1 - delta) ^ t := by simp

end ECRuntimeMOCO
