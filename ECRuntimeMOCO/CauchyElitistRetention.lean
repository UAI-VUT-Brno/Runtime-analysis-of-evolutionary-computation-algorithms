import ECRuntimeMOCO.CauchyRegionTargetTransition

/-!
# C2 / F2, Stage 540: normalized elitist Cauchy retention

Raw Cauchy mutation is not absorbing at an already successful point. An
explicit elitist target-selection rule is therefore essential when using
Rudolph's geometric-survival theorem. Here target states are made absorbing
by choosing a Dirac measure at the current parent, while outside states
sample the *normalized independent translated-Cauchy law*.

A measurable Markov kernel for this map and a region-respecting population
process remain to be constructed. No global minorant on an unbounded
parent-state space is asserted.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- State-indexed Cauchy transition with explicit absorbing elitist selection
once the target has been reached. -/
noncomputable def cauchyElitistTransition (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    TargetTransition (RealPoint d) := by
  classical
  exact ⟨(fun center =>
      if center ∈ target then Measure.dirac center
      else independentTranslatedCauchyLaw d center scale), target, htarget⟩

/-- Every state-dependent elitist transition law is a probability measure. -/
theorem cauchyElitistTransition_probability (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (center : RealPoint d) :
    IsProbabilityMeasure
      ((cauchyElitistTransition d scale target htarget).transition center) := by
  classical
  by_cases hc : center ∈ target
  · simpa [cauchyElitistTransition, hc] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac center))
  · simpa [cauchyElitistTransition, hc] using
      (independentTranslatedCauchyLaw_probability d center scale)

/-- Target states stay inside the target with probability one under the
elitist selection rule (unlike under unmodified Cauchy mutation). -/
theorem cauchyElitistTransition_absorbs (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target) :
    absorbsTarget (cauchyElitistTransition d scale target htarget) := by
  classical
  intro center hc
  -- The absorbing hypothesis is stated using the target *field*; unfold
  -- that projection before selecting the target branch of the transition.
  change center ∈ target at hc
  change (if center ∈ target then
      (Measure.dirac center : Measure (RealPoint d))
    else independentTranslatedCauchyLaw d center scale) target = 1
  simp [hc, htarget]

/-- For a center not yet in the target, elitist selection agrees exactly
with the original, correctly normalized Cauchy mutation law. -/
theorem cauchyElitistTransition_outside (d : Nat) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (center : RealPoint d) (hc : center ∉ target) :
    targetMass (cauchyElitistTransition d scale target htarget) center =
      independentTranslatedCauchyLaw d center scale target := by
  simp [targetMass, cauchyElitistTransition, hc]

/-- The same parent-independent probability minorant survives elitist
retention for every still-unsuccessful parent in the admissible region. -/
theorem cauchyElitistTransition_region_entry (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target) :
    ∀ center, center ∈ region → center ∉ target →
      (∏ i : Fin d, lower i * volume (boxes i)) ≤
        targetMass (cauchyElitistTransition d scale target htarget) center := by
  intro center hreg hnot
  rw [cauchyElitistTransition_outside d scale target htarget center hnot]
  exact independentCauchy_region_uniform_entry
    d scale hscale region target boxes hboxes lower hminor hsubset center hreg

end ECRuntimeMOCO
