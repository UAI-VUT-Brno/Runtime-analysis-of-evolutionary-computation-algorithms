import ECRuntimeMOCO.RudolphPathPrefixSurvival

/-!
# C1 / Stage 634: almost-sure hitting in the constructed path interface

The verified path-prefix result makes the never-hit event null when the
path law has the right iterated-kernel marginal. This theorem presents the
corresponding pathwise almost-sure hitting assertion, without assuming
independence of time coordinates. Specializing Ionescu--Tulcea to the
homogeneous source kernel remains explicit work.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A marginal-compatible Markov trajectory hits the absorbing target at
some finite time almost surely under a positive uniform entry minorant. -/
theorem MarkovTargetKernel.path_eventually_hits_ae_of_marginals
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
    ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t ∈ model.target := by
  rw [ae_iff]
  simpa only [Set.mem_setOf_eq, not_exists, not_not] using
    (model.path_never_hit_measure_zero_of_marginals
      delta hdelta habs hentry start pathLaw hmarginal)

end ECRuntimeMOCO
