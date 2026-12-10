import ECRuntimeMOCO.ZhangHu2015Proofs
import ECRuntimeMOCO.NormalizedContinuousLaws

/-!
# C2: explicit Cauchy transition-density minorization on bounded displacement

This is a deterministic analytic inequality.  For a true target-entry
probability bound, the next stages must connect this product density to the
Mathlib product Cauchy measure, prove the target has positive Lebesgue volume,
and integrate the pointwise estimate.  No sampling law is fabricated here.
-/

namespace ECRuntimeMOCO

/-- A centered Cauchy density is bounded from below on a square-bounded
interval by the density at its bounding radius. -/
theorem cauchyDensity_ge_of_sq_le (sigma R z : Real)
    (hsigma : 0 < sigma) (hz : z ^ 2 ≤ R ^ 2) :
    sigma / (Real.pi * (sigma ^ 2 + R ^ 2)) ≤
      cauchyDensity sigma z := by
  unfold cauchyDensity
  have hlarge : 0 < Real.pi * (sigma ^ 2 + R ^ 2) := by positivity
  have hsmall : 0 < Real.pi * (sigma ^ 2 + z ^ 2) := by positivity
  have hden : Real.pi * (sigma ^ 2 + z ^ 2) ≤
      Real.pi * (sigma ^ 2 + R ^ 2) := by
    have hsum : sigma ^ 2 + z ^ 2 ≤ sigma ^ 2 + R ^ 2 := by
      linarith
    exact mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
  apply (div_le_div_iff₀ hlarge hsmall).2
  exact mul_le_mul_of_nonneg_left hden hsigma.le

/-- A bounded-coordinate displacement gives a *uniform positive* lower
bound for the product Cauchy transition density. -/
theorem cauchyTransitionDensity_ge_pow_of_sq_le {d : Nat}
    (sigma R : Real) (hsigma : 0 < sigma)
    (x y : RealPoint d)
    (hbounded : ∀ i : Fin d, (y i - x i) ^ 2 ≤ R ^ 2) :
    (sigma / (Real.pi * (sigma ^ 2 + R ^ 2))) ^ d ≤
      cauchyTransitionDensity sigma x y := by
  unfold cauchyTransitionDensity
  apply productCauchyDensity_ge_pow_of_coordinate_lower
  · positivity
  · intro i
    exact cauchyDensity_ge_of_sq_le sigma R (displacement x y i)
      hsigma (hbounded i)

/-- Product-Cauchy transitions are symmetric as real densities. -/
theorem cauchyTransitionDensity_symm {d : Nat}
    (sigma : Real) (x y : RealPoint d) :
    cauchyTransitionDensity sigma x y =
      cauchyTransitionDensity sigma y x := by
  unfold cauchyTransitionDensity productCauchyDensity
  apply Finset.prod_congr rfl
  intro i hi
  have hneg : displacement y x i = -(displacement x y i) := by
    dsimp [displacement]
    ring
  rw [hneg, cauchyDensity_even]

/-- The analogous symmetry holds for Gaussian transition densities. -/
theorem gaussianTransitionDensity_symm {d : Nat}
    (sigma : Real) (x y : RealPoint d) :
    gaussianTransitionDensity sigma x y =
      gaussianTransitionDensity sigma y x := by
  unfold gaussianTransitionDensity productGaussianDensity
  apply Finset.prod_congr rfl
  intro i hi
  have hneg : displacement y x i = -(displacement x y i) := by
    dsimp [displacement]
    ring
  rw [hneg, gaussianDensity_even]

end ECRuntimeMOCO
