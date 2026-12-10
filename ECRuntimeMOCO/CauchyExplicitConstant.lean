import ECRuntimeMOCO.ContinuousBoxMinorization

/-!
# C2: published fixed-scale Cauchy lower constant

The Zhang--Hu (2015) fixed scale sigma = 2b reduces the bounded-box
pointwise density lower bound to (4*pi*b)^(-d). This *analytic density*
statement requires b>0 and endpoints inside [-b,b]^d. Linking it to the
probability of hitting a measurable positive-volume target is still open.
-/

namespace ECRuntimeMOCO

/-- Exact simplification of the one-dimensional lower density constant when
the Cauchy scale equals the box diameter. -/
theorem cauchy_fixedScale_lower_constant (b : Real) (hb : 0 < b) :
    (2 * b) / (Real.pi * ((2 * b) ^ 2 + (2 * b) ^ 2)) =
      1 / (4 * Real.pi * b) := by
  have hden1 : 0 < Real.pi * ((2 * b) ^ 2 + (2 * b) ^ 2) := by
    positivity
  have hden2 : 0 < 4 * Real.pi * b := by positivity
  apply (div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)).2
  ring

/-- On [-b,b]^d, coordinatewise Cauchy mutation with scale 2b has the
explicit uniform density minorant used in the source paper. This is not
a lower bound on an integral until a normalized mutation kernel is linked. -/
theorem cauchyTransitionDensity_ge_source_constant {d : Nat}
    (b : Real) (hb : 0 < b)
    (x y : RealPoint d)
    (hx : ∀ i : Fin d, -b ≤ x i ∧ x i ≤ b)
    (hy : ∀ i : Fin d, -b ≤ y i ∧ y i ≤ b) :
    (1 / (4 * Real.pi * b)) ^ d ≤
      cauchyTransitionDensity (2 * b) x y := by
  have hbound := cauchyTransitionDensity_ge_of_box
    (2 * b) b (by positivity) hb.le x y hx hy
  rw [cauchy_fixedScale_lower_constant b hb] at hbound
  exact hbound

end ECRuntimeMOCO
