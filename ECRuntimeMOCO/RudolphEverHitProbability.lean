import ECRuntimeMOCO.RudolphPathWindowProbability
import ECRuntimeMOCO.RudolphEverVisitEvents

/-!
# C1 / Rudolph (1996), Stage 574: geometric ever-hit lower envelope

The paper's first-visit event is an event on entire sample paths, not an
assumed independent sequence of marginal states.  For a process with the
correct Markov marginals, every finite-time survival certificate carries
through to the probability of ever entering the target.  A genuine
Ionescu--Tulcea path law with those marginals is still required to instantiate
this theorem in the general measurable-space setting.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The event of ever hitting the target inherits *all* the geometric
lower bounds from the normalized iterated Markov marginals. -/
theorem MarkovTargetKernel.path_ever_hit_ge_geometric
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
      pathLaw (EverVisits
        (fun (path : Nat → State) (i : Nat) => path i) model.target) := by
  calc
    1 - (1 - delta) ^ t ≤
        pathLaw (VisitsWithin
          (fun (path : Nat → State) (i : Nat) => path i) model.target t) :=
      model.path_window_hit_ge_geometric delta habs hentry
        start pathLaw hmarginal t
    _ ≤ pathLaw (EverVisits
        (fun (path : Nat → State) (i : Nat) => path i) model.target) :=
      measure_mono (by
        intro path hpath
        rcases hpath with ⟨k, _hk, htarget⟩
        exact ⟨k, htarget⟩)

end ECRuntimeMOCO
