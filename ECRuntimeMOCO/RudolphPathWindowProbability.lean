import ECRuntimeMOCO.RudolphAbsorbingPathEvents
import ECRuntimeMOCO.RudolphPointStartedSurvival

/-!
# C1 / Rudolph (1996), Stage 569: first-hit probability on genuine paths

Lift geometric bounds for the actual iterated Mathlib Markov state laws
to a finite-window *path hitting event*. This theorem assumes only correct
one-time path marginals, not independent time coordinates. Constructing
the general-state Ionescu--Tulcea path law is the next missing step.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Whenever a path measure has the correct marginals for the recursively
constructed Markov laws, it inherits a finite-window probability of having
HIT the target, without assuming that trajectories are absorbing. -/
theorem MarkovTargetKernel.path_window_hit_ge_geometric
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hmarginal : ∀ t : Nat,
      pathLaw {path | path t ∈ model.target} =
        model.iteratedLaw (Measure.dirac start) t model.target)
    (t : Nat) :
    1 - (1 - delta) ^ t ≤
      pathLaw (VisitsWithin (fun path i => path i) model.target t) := by
  calc
    1 - (1 - delta) ^ t ≤
        model.iteratedLaw (Measure.dirac start) t model.target :=
      model.dirac_target_mass_ge delta habs hentry start t
    _ = pathLaw {path | path t ∈ model.target} := (hmarginal t).symm
    _ ≤ pathLaw (VisitsWithin (fun (path : Nat → State) (i : Nat) => path i) model.target t) :=
      measure_mono (terminal_target_subset_visitsWithin
        (fun (path : Nat → State) (i : Nat) => path i) model.target t)

end ECRuntimeMOCO
