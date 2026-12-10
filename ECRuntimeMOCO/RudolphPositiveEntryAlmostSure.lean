import ECRuntimeMOCO.RudolphPathAlmostSureTail
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C1 / Rudolph (1996), Stage 594: positive entry gives a.s. hitting

Mathlib's `ENNReal.eq_zero_of_le_mul_pow` eliminates the former auxiliary
small-geometric-tail hypothesis: if a proper probability Markov kernel has
an absorbing measurable target and a *strictly positive* uniform entry
lower bound, a path law with the correct Markov marginals visits the target
with probability one. General-state path-law existence/marginals remain
a separate formalization obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Strictly positive uniform target-entry probability suffices for almost
sure eventual hitting on an actual probability path space; no independence
of time coordinates is imposed. -/
theorem MarkovTargetKernel.path_ever_hit_eq_one_of_positive_entry
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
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
  have hcontract : 1 - delta < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hdelta)
  have hpow_le (t : Nat) : (1 - delta) ^ t ≤ (1 : ENNReal) :=
    pow_le_one₀ (bot_le : (0 : ENNReal) ≤ 1 - delta) (tsub_le_self)
  have hnever (t : Nat) : pathLaw hitᶜ ≤ (1 - delta) ^ t := by
    calc
      pathLaw hitᶜ ≤ 1 - (1 - (1 - delta) ^ t) :=
        model.path_never_hit_le_geometric_complement
          delta habs hentry start pathLaw hprob hmarginal t
      _ = (1 - delta) ^ t :=
        ENNReal.sub_sub_cancel (by simp) (hpow_le t)
  have hzero : pathLaw hitᶜ = 0 := by
    apply ENNReal.eq_zero_of_le_mul_pow
      (ε := (1 : NNReal)) hcontract
    intro t
    calc
      pathLaw hitᶜ ≤ (1 - delta) ^ t := hnever t
      _ = ((1 : NNReal) : ENNReal) * (1 - delta) ^ t := by simp
  have hevent : MeasurableSet hit := model.path_ever_hit_measurable
  have hcomp : pathLaw (hitᶜ)ᶜ = 1 - pathLaw hitᶜ :=
    prob_compl_eq_one_sub hevent.compl
  simpa only [compl_compl, hzero, tsub_zero] using hcomp

end ECRuntimeMOCO
