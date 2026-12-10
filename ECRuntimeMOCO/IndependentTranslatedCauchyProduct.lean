import ECRuntimeMOCO.TranslatedCauchyTargetLaw
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# C2, Stage 510: actual normalized multi-coordinate Cauchy mutation

This constructs the finite independent product of Mathlib's translated,
normalized univariate Cauchy measures. Its product-rectangle probability is
an exact theorem, including dimension zero. The remaining steps are to
identify its joint density with the analytic product density of
`ZhangHu2015.lean`, transfer the box minorant to *arbitrary* measurable
subsets of that box, and then form the EP population-selection kernel.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Independent Cauchy mutations, one coordinate for every index in `Fin d`,
with a common nonnegative scale and coordinate-dependent center. -/
noncomputable def independentTranslatedCauchyLaw (d : Nat)
    (center : RealPoint d) (scale : NNReal) :
    Measure (RealPoint d) :=
  Measure.pi (fun i : Fin d =>
    ProbabilityTheory.cauchyMeasure (center i) scale)

/-- The finite-dimensional law is genuinely normalized: each marginal is
a Mathlib probability measure, and `Measure.pi` preserves probability. -/
theorem independentTranslatedCauchyLaw_probability (d : Nat)
    (center : RealPoint d) (scale : NNReal) :
    IsProbabilityMeasure (independentTranslatedCauchyLaw d center scale) := by
  unfold independentTranslatedCauchyLaw
  infer_instance

/-- Exact product-rectangle probability of independent translated Cauchy
coordinates. We do not assume independence as a separate axiom. -/
theorem independentTranslatedCauchyLaw_rectangle (d : Nat)
    (center : RealPoint d) (scale : NNReal)
    (boxes : Fin d → Set Real) :
    independentTranslatedCauchyLaw d center scale (Set.univ.pi boxes) =
      ∏ i : Fin d,
        ProbabilityTheory.cauchyMeasure (center i) scale (boxes i) := by
  unfold independentTranslatedCauchyLaw
  exact Measure.pi_pi
    (fun i : Fin d => ProbabilityTheory.cauchyMeasure (center i) scale)
    boxes

/-- If each coordinate's Cauchy law assigns positive probability to its
target interval, their independently sampled joint box has positive mass. -/
theorem independentTranslatedCauchyLaw_rectangle_pos (d : Nat)
    (center : RealPoint d) (scale : NNReal)
    (boxes : Fin d → Set Real)
    (hpositive : ∀ i : Fin d,
      0 < ProbabilityTheory.cauchyMeasure (center i) scale (boxes i)) :
    0 < independentTranslatedCauchyLaw d center scale
      (Set.univ.pi boxes) := by
  rw [independentTranslatedCauchyLaw_rectangle]
  classical
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact ENNReal.mul_pos_iff.mpr ⟨hpositive i, ih⟩

end ECRuntimeMOCO
