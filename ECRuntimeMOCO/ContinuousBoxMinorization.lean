import ECRuntimeMOCO.ContinuousDensityBounds

/-!
# C2: Cauchy density minorization over a real coordinate box

The product-Cauchy pointwise density lower bound now applies whenever
both decision points are in a coordinate box. The next bridge must identify
this analytic density with the Mathlib normalized product Cauchy law and
integrate over a positive-volume target set before a runtime theorem can be
stated.
-/

namespace ECRuntimeMOCO

/-- Mathlib's normalized Cauchy law is literally its Lebesgue-density
measure when the scale is nonzero. This is the measure-level input to
converting the pointwise minorization into a target-hitting bound. -/
theorem centeredCauchyLaw_withDensity
    (scale : NNReal) (hscale : scale ≠ 0) :
    centeredCauchyLaw scale =
      MeasureTheory.volume.withDensity (ProbabilityTheory.cauchyPDF 0 scale) := by
  unfold centeredCauchyLaw
  exact ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hscale

/-- A coordinate bounded by ±b at both endpoints moves by at most 2b. -/
theorem sq_displacement_le_four_sq_of_box
    (b x y : Real) (_hb : 0 ≤ b)
    (hxlo : -b ≤ x) (hxhi : x ≤ b)
    (hylo : -b ≤ y) (hyhi : y ≤ b) :
    (y - x) ^ 2 ≤ (2 * b) ^ 2 := by
  have hlo : -(2 * b) ≤ y - x := by linarith
  have hhi : y - x ≤ 2 * b := by linarith
  have hprod : 0 ≤ ((2 * b) - (y - x)) *
      ((2 * b) + (y - x)) := by
    apply mul_nonneg <;> linarith
  nlinarith

/-- Every pair of points in a coordinate box has an explicitly bounded
product-Cauchy transition density, uniformly over the parent and child. -/
theorem cauchyTransitionDensity_ge_of_box {d : Nat}
    (sigma b : Real) (hsigma : 0 < sigma) (hb : 0 ≤ b)
    (x y : RealPoint d)
    (hx : ∀ i : Fin d, -b ≤ x i ∧ x i ≤ b)
    (hy : ∀ i : Fin d, -b ≤ y i ∧ y i ≤ b) :
    (sigma / (Real.pi * (sigma ^ 2 + (2 * b) ^ 2))) ^ d ≤
      cauchyTransitionDensity sigma x y := by
  apply cauchyTransitionDensity_ge_pow_of_sq_le sigma (2 * b) hsigma x y
  intro i
  exact sq_displacement_le_four_sq_of_box b (x i) (y i)
    hb (hx i).1 (hx i).2 (hy i).1 (hy i).2

end ECRuntimeMOCO
