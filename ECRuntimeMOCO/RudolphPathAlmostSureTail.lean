import ECRuntimeMOCO.RudolphEverHitFailureMass

/-!
# C1 / Rudolph (1996), Stage 589: zero never-hit mass from geometric tails

This separates the path-theoretic conclusion from the geometric analytic
limit. Any actual normalized Markov trajectory with the correct marginals
hits an absorbing target almost surely once the survival-envelope family
can be made arbitrarily small. A later step can discharge this numerical
hypothesis from a strictly positive proper ENNReal entry parameter.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- If the geometric *upper envelopes* of the never-hit probability become
arbitrarily small, the full path hits the measurable target almost surely.
The argument requires neither independent coordinates nor a declaration of
path-law existence; that law and its marginals are stated explicitly. -/
theorem MarkovTargetKernel.path_ever_hit_eq_one_of_small_geometric_tail
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (htail : ∀ ε : ENNReal, 0 < ε →
      ∃ t : Nat, 1 - (1 - (1 - delta) ^ t) < ε)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hprob : IsProbabilityMeasure pathLaw)
    (hmarginal : ∀ t : Nat,
      pathLaw {path | path t ∈ model.target} =
        model.iteratedLaw (Measure.dirac start) t model.target) :
    pathLaw (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target) = 1 := by
  letI : IsProbabilityMeasure pathLaw := hprob
  let hit : Set (Nat → State) :=
    EverVisits (fun (path : Nat → State) (i : Nat) => path i) model.target
  have hnever (t : Nat) :
      pathLaw hitᶜ ≤ 1 - (1 - (1 - delta) ^ t) := by
    exact model.path_never_hit_le_geometric_complement
      delta habs hentry start pathLaw hprob hmarginal t
  have hzero : pathLaw hitᶜ = 0 := by
    by_contra hne
    have hpos : (0 : ENNReal) < pathLaw hitᶜ :=
      bot_lt_iff_ne_bot.mpr hne
    obtain ⟨t, ht⟩ := htail (pathLaw hitᶜ) hpos
    exact (not_lt_of_ge (hnever t)) ht
  have hevent : MeasurableSet hit := model.path_ever_hit_measurable
  have hcomp : pathLaw (hitᶜ)ᶜ = 1 - pathLaw hitᶜ :=
    prob_compl_eq_one_sub hevent.compl
  simpa only [compl_compl, hzero, tsub_zero] using hcomp

end ECRuntimeMOCO
