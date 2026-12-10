import ECRuntimeMOCO.ZhangHu2015

/-!
# C2 proof candidates: continuous mutation density facts

Elementary positivity, symmetry, and translation properties for the fixed-
scale density specifications. No dependency on C1 hitting-time proofs is needed;
removing that import makes the two continuous tracks independently compilable. These build toward the Cauchy lower bound and
Gaussian analogue in Zhang--Hu (2015). Product densities are not yet linked
to actual probability measures or to a normalized EP population kernel;
therefore no published expected-runtime formula is claimed.
-/

open scoped BigOperators

namespace ECRuntimeMOCO

/-- Positive Cauchy scale gives a strictly positive density everywhere. -/
theorem cauchyDensity_pos (sigma z : Real) (hsigma : 0 < sigma) :
    0 < cauchyDensity sigma z := by
  unfold cauchyDensity
  positivity

/-- The Cauchy density is symmetric around zero. -/
theorem cauchyDensity_even (sigma z : Real) :
    cauchyDensity sigma (-z) = cauchyDensity sigma z := by
  simp [cauchyDensity]

/-- A product of coordinatewise positive Cauchy densities remains positive. -/
theorem productCauchyDensity_pos {d : Nat} (sigma : Real)
    (hsigma : 0 < sigma) (delta : RealPoint d) :
    0 < productCauchyDensity sigma delta := by
  classical
  unfold productCauchyDensity
  apply Finset.prod_pos
  intro i hi
  exact cauchyDensity_pos sigma (delta i) hsigma

/-- Positive Gaussian scale gives a strictly positive normal density. -/
theorem gaussianDensity_pos (sigma z : Real) (hsigma : 0 < sigma) :
    0 < gaussianDensity sigma z := by
  unfold gaussianDensity
  positivity

/-- The Gaussian density is symmetric around zero. -/
theorem gaussianDensity_even (sigma z : Real) :
    gaussianDensity sigma (-z) = gaussianDensity sigma z := by
  simp [gaussianDensity]

/-- A finite product of positive Gaussian densities is strictly positive. -/
theorem productGaussianDensity_pos {d : Nat} (sigma : Real)
    (hsigma : 0 < sigma) (delta : RealPoint d) :
    0 < productGaussianDensity sigma delta := by
  classical
  unfold productGaussianDensity
  apply Finset.prod_pos
  intro i hi
  exact gaussianDensity_pos sigma (delta i) hsigma

/-- A point displaced by itself yields the zero displacement vector. -/
theorem displacement_self {d : Nat} (x : RealPoint d) :
    displacement x x = (fun _ => 0) := by
  funext i
  simp [displacement]

/-- A positive-scale Cauchy transition density is positive between any
pair of points, independently of the objective function. -/
theorem cauchyTransitionDensity_pos {d : Nat} (sigma : Real)
    (hsigma : 0 < sigma) (x y : RealPoint d) :
    0 < cauchyTransitionDensity sigma x y := by
  exact productCauchyDensity_pos sigma hsigma (displacement x y)

/-- Positive-scale product-Gaussian transitions likewise have positive density. -/
theorem gaussianTransitionDensity_pos {d : Nat} (sigma : Real)
    (hsigma : 0 < sigma) (x y : RealPoint d) :
    0 < gaussianTransitionDensity sigma x y := by
  exact productGaussianDensity_pos sigma hsigma (displacement x y)

/-- Componentwise positive lower density bounds yield a product lower bound.
The product step uses Mathlib's `Finset.prod_le_prod`; it must be combined
with an actual measure integral before claiming a positive-volume hit. -/
theorem productCauchyDensity_ge_pow_of_coordinate_lower {d : Nat}
    (sigma lower : Real) (delta : RealPoint d)
    (hlower_nonneg : 0 ≤ lower)
    (hlower : ∀ i : Fin d, lower ≤ cauchyDensity sigma (delta i)) :
    lower ^ d ≤ productCauchyDensity sigma delta := by
  classical
  unfold productCauchyDensity
  calc
    lower ^ d = ∏ _i : Fin d, lower := by simp
    _ ≤ ∏ i : Fin d, cauchyDensity sigma (delta i) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact hlower_nonneg
      · intro i hi
        exact hlower i

/-- The same Mathlib product-comparison lemma applies to Gaussian mutation;
this is a finite-dimensional density statement, not a measure bound. -/
theorem productGaussianDensity_ge_pow_of_coordinate_lower {d : Nat}
    (sigma lower : Real) (delta : RealPoint d)
    (hlower_nonneg : 0 ≤ lower)
    (hlower : ∀ i : Fin d, lower ≤ gaussianDensity sigma (delta i)) :
    lower ^ d ≤ productGaussianDensity sigma delta := by
  classical
  unfold productGaussianDensity
  calc
    lower ^ d = ∏ _i : Fin d, lower := by simp
    _ ≤ ∏ i : Fin d, gaussianDensity sigma (delta i) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact hlower_nonneg
      · intro i hi
        exact hlower i

end ECRuntimeMOCO
