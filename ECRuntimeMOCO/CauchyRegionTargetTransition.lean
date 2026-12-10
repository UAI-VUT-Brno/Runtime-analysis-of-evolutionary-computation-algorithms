import ECRuntimeMOCO.CauchyUniformRegionEntry
import ECRuntimeMOCO.Rudolph1996Proofs

/-!
# C2 / F2, Stage 535: normalized regional target-transition model

This imports the *actual Mathlib probability measure* produced by the
independent translated-Cauchy law into C1's target-transition interface.
The region-limited entry bound is kept explicit. It is intentionally not
claimed to hold for all centers in an unbounded Euclidean space: a fixed
Cauchy scale cannot generally provide a global positive entry minorant
for a bounded target under arbitrarily distant translations.
A measurable Markov kernel on a region-constrained EP state space and the
selection/retention process remain to be constructed.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A fully normalized family of Cauchy transition measures with a
measurable target; no fictitious global bounded-search-space claim. -/
noncomputable def cauchyTargetTransition (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    TargetTransition (RealPoint d) :=
  { transition := fun center => independentTranslatedCauchyLaw d center scale
    target := target
    target_measurable := htarget }

/-- Every state-dependent transition law is a genuine probability measure. -/
theorem cauchyTargetTransition_probability (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (center : RealPoint d) :
    IsProbabilityMeasure
      ((cauchyTargetTransition d scale target htarget).transition center) := by
  change IsProbabilityMeasure
    (independentTranslatedCauchyLaw d center scale)
  exact independentTranslatedCauchyLaw_probability d center scale

/-- A parent-independent lower minorant on a bounded region becomes a
uniform target-entry guarantee for the correctly normalized model,
without extending it unjustifiably beyond the admissible parent region. -/
theorem cauchyTargetTransition_entry_on_region (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ≤ target) :
    ∀ center, center ∈ region →
      (∏ i : Fin d, lower i * volume (boxes i)) ≤
        targetMass (cauchyTargetTransition d scale target htarget) center := by
  intro center hc
  change (∏ i : Fin d, lower i * volume (boxes i)) ≤
    independentTranslatedCauchyLaw d center scale target
  exact independentCauchy_region_uniform_entry
    d scale hscale region target boxes hboxes lower hminor hsubset center hc

end ECRuntimeMOCO
