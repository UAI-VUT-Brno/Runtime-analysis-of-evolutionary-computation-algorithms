import ECRuntimeMOCO.Rudolph1996
import Mathlib

/-!
# C2: Zhang and Hu (2015) - fixed-parameter continuous EP

The density expressions below fix parameter conventions but are not yet
connected to probability measures or an absorbing population Markov chain.
The published expected-runtime formulas, as well as identified typographical
or recurrence concerns, require separate statement and proof audits.
-/

open scoped BigOperators

namespace ECRuntimeMOCO

/-- A continuous decision point of fixed finite dimension. -/
abbrev RealPoint (d : Nat) := Fin d -> Real

/-- Problem and fixed positive mutation scale for continuous evolutionary programming. -/
structure FixedScaleEP (d : Nat) where
  /-- Fitness to minimize. -/
  fitness : RealPoint d -> Real
  /-- Allowed decision region. -/
  searchRegion : Set (RealPoint d)
  /-- Designated epsilon-optimal set (specified externally). -/
  targetRegion : Set (RealPoint d)
  /-- Fixed mutation scale. -/
  scale : Real
  /-- The scale is strictly positive. -/
  scale_pos : 0 < scale

/-- Univariate centered Cauchy density with positive scale sigma. -/
noncomputable def cauchyDensity (sigma z : Real) : Real :=
  sigma / (Real.pi * (sigma ^ 2 + z ^ 2))

/-- Univariate centered Gaussian density with positive standard deviation sigma. -/
noncomputable def gaussianDensity (sigma z : Real) : Real :=
  Real.exp (-(z ^ 2) / (2 * sigma ^ 2)) /
    (Real.sqrt (2 * Real.pi) * sigma)

/-- Product density for independent coordinatewise Cauchy mutation. -/
noncomputable def productCauchyDensity {d : Nat}
    (sigma : Real) (delta : RealPoint d) : Real :=
  ∏ i : Fin d, cauchyDensity sigma (delta i)

/-- Product density for independent coordinatewise Gaussian mutation. -/
noncomputable def productGaussianDensity {d : Nat}
    (sigma : Real) (delta : RealPoint d) : Real :=
  ∏ i : Fin d, gaussianDensity sigma (delta i)

/-- Coordinatewise displacement required to mutate `x` to `y`. -/
def displacement {d : Nat} (x y : RealPoint d) : RealPoint d :=
  fun i => y i - x i

/-- Product-Cauchy transition density from one search point to another. -/
noncomputable def cauchyTransitionDensity {d : Nat}
    (sigma : Real) (x y : RealPoint d) : Real :=
  productCauchyDensity sigma (displacement x y)

/-- Product-Gaussian transition density from one search point to another. -/
noncomputable def gaussianTransitionDensity {d : Nat}
    (sigma : Real) (x y : RealPoint d) : Real :=
  productGaussianDensity sigma (displacement x y)

end ECRuntimeMOCO
