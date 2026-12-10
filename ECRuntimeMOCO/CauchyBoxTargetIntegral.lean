import ECRuntimeMOCO.CauchyMeasureMinorization

/-!
# C2, Stage 500: multidimensional density-to-target integration

This bridges the *explicit* coordinate-box Cauchy density minorant to the
Lebesgue mass of a measurable target.  The resulting weighted measure is
not yet identified with the translated normalized product Cauchy kernel;
that identification (and EP population selection) remains an open step.
The proof reuses Mathlib's `withDensity`, `setLIntegral_const`, and monotonicity.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Every measurable subset of a coordinate box has a quantitative
uniform product-Cauchy density-mass minorant, independent of the parent
inside that box.  The measure on the right is explicitly `volume.withDensity`;
normalization as a product Cauchy law is not asserted here. -/
theorem cauchyBoxTarget_integral_lower {d : Nat}
    (b : Real) (hb : 0 < b) (x : RealPoint d)
    (hx : ∀ i : Fin d, -b ≤ x i ∧ x i ≤ b)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (hbox : ∀ y, y ∈ target →
      ∀ i : Fin d, -b ≤ y i ∧ y i ≤ b) :
    ENNReal.ofReal ((1 / (4 * Real.pi * b)) ^ d) *
      (volume target) ≤
      ((volume : Measure (RealPoint d)).withDensity
        (fun y => ENNReal.ofReal
          (cauchyTransitionDensity (2 * b) x y))) target := by
  apply withDensity_target_mass_lower
    (volume : Measure (RealPoint d))
    (fun y => ENNReal.ofReal (cauchyTransitionDensity (2 * b) x y))
    target htarget (ENNReal.ofReal ((1 / (4 * Real.pi * b)) ^ d))
  intro y hy
  exact ENNReal.ofReal_le_ofReal
    (cauchyTransitionDensity_ge_source_constant b hb x y hx (hbox y hy))

end ECRuntimeMOCO
