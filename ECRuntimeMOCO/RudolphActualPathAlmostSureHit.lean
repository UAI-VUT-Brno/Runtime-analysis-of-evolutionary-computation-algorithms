import ECRuntimeMOCO.RudolphActualAllTimeMarginal
import ECRuntimeMOCO.RudolphPathAlmostSureHitting

/-!
# C1-B3: actual homogeneous trajectory reaches its target almost surely

Pass A. The previously verified geometric survival estimate is valid for
iterates of the source-model Markov kernel, and the previously certified
path-event theorem bounds nonvisit events by their endpoint state marginal.
The Proof 96/97 all-time marginal bridge removes its *only* unverified
path-law compatibility hypothesis by identifying it with Mathlib's actual
Ionescu--Tulcea trajectory. No independent increments or replacement path
law are used. This establishes almost-sure first hitting under the explicit
uniform positive entry and absorption conditions of `MarkovTargetKernel`.
Permanent residence and correspondence to Rudolph (1996)'s exact conclusion
still need a separate verified pathwise absorption bridge.

Pass B. Use `Measure.map_apply` at each coordinate and instantiate the
already verified `path_eventually_hits_ae_of_marginals` theorem.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The genuine homogeneous trajectory, not an assumed marginal-compatible
path law, visits its measurable absorbing target at some finite time a.s. -/
theorem MarkovTargetKernel.actual_homogeneous_path_eventually_hits_ae
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) :
    ∀ᵐ path ∂(model.homogeneousTrajectoryLaw start),
      ∃ t : Nat, path t ∈ model.target := by
  have hmarginal (t : Nat) :
      (model.homogeneousTrajectoryLaw start)
        {path : Nat → State | path t ∈ model.targetᶜ} =
      model.iteratedLaw (Measure.dirac start) t model.targetᶜ := by
    calc
      (model.homogeneousTrajectoryLaw start)
          {path : Nat → State | path t ∈ model.targetᶜ} =
        (Measure.map (fun path : Nat → State => path t)
          (model.homogeneousTrajectoryLaw start)) model.targetᶜ := by
            rw [Measure.map_apply (measurable_pi_apply t)
              model.target_measurable.compl]
            rfl
      _ = model.iteratedLaw (Measure.dirac start) t model.targetᶜ := by
        rw [model.homogeneousTrajectoryLaw_marginal_eq_iteratedLaw start t]
  exact model.path_eventually_hits_ae_of_marginals
    delta hdelta habs hentry start (model.homogeneousTrajectoryLaw start)
    hmarginal

end ECRuntimeMOCO
