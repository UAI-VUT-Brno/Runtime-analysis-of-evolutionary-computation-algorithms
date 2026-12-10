import ECRuntimeMOCO.CauchyElitistRetention

/-!
# C2 / Zhang--Hu (2015), Stage 545: region-uniform elitist target entry

The normalized Cauchy mutation yields a common positive minorant for
parents in a specified admissible region. After the elitist correction,
*the same bound applies to already-successful parents*: they are absorbed
and therefore hit the target with probability one. This statement keeps
the region hypothesis explicit; it does not claim uniform positive mass
for bounded targets from arbitrary distant parents.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The Cauchy product-density minorant cannot exceed one, since it is
bounded by the probability of the target under a normalized law. -/
theorem independentCauchy_region_minorant_le_one (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d))
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target)
    (center : RealPoint d) (hreg : center ∈ region) :
    (∏ i : Fin d, lower i * volume (boxes i)) ≤ 1 := by
  have hprob := independentCauchy_region_uniform_entry
    d scale hscale region target boxes hboxes lower hminor hsubset center hreg
  letI : IsProbabilityMeasure (independentTranslatedCauchyLaw d center scale) :=
    independentTranslatedCauchyLaw_probability d center scale
  calc
    (∏ i : Fin d, lower i * volume (boxes i)) ≤
        independentTranslatedCauchyLaw d center scale target := hprob
    _ ≤ independentTranslatedCauchyLaw d center scale Set.univ :=
      measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- The existing bounded-region target minorant is valid for *all* parents
in the admissible region, including those already in the target, under the
explicit elitist absorption rule. -/
theorem cauchyElitistTransition_region_entry_all (d : Nat)
    (scale : NNReal) (hscale : scale ≠ 0)
    (region target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (boxes : Fin d → Set Real)
    (hboxes : ∀ i : Fin d, MeasurableSet (boxes i))
    (lower : Fin d → ENNReal)
    (hminor : ∀ center, center ∈ region →
      ∀ i : Fin d, ∀ y, y ∈ boxes i →
        lower i ≤ ProbabilityTheory.cauchyPDF (center i) scale y)
    (hsubset : Set.univ.pi boxes ⊆ target) :
    ∀ center, center ∈ region →
      (∏ i : Fin d, lower i * volume (boxes i)) ≤
        targetMass (cauchyElitistTransition d scale target htarget) center := by
  intro center hreg
  by_cases hc : center ∈ target
  · rw [cauchyElitistTransition_absorbs d scale target htarget center hc]
    exact independentCauchy_region_minorant_le_one
      d scale hscale region target boxes hboxes lower hminor hsubset
      center hreg
  · exact cauchyElitistTransition_region_entry
      d scale hscale region target htarget boxes hboxes lower hminor hsubset
      center hreg hc

end ECRuntimeMOCO
