import ECRuntimeMOCO.ZhangHu2015
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# C2: reuse Mathlib's normalized Gaussian and Cauchy measures

The source paper's fixed-scale density formulas are not themselves probability
laws. These canonical measures carry the normalization proof from Mathlib.
The still-open bridge is the pointwise density identity for a real scale,
followed by a positive-volume target-integral lower bound and a genuine EP
population transition kernel.
-/

namespace ECRuntimeMOCO

/-- Centered Cauchy law with a nonnegative scale, including the zero-scale
Dirac case as defined by Mathlib. -/
noncomputable def centeredCauchyLaw (scale : NNReal) : MeasureTheory.Measure Real :=
  ProbabilityTheory.cauchyMeasure 0 scale

/-- Reuse Mathlib's canonical Cauchy normalization. -/
instance centeredCauchyLaw_probability (scale : NNReal) :
    MeasureTheory.IsProbabilityMeasure (centeredCauchyLaw scale) := by
  unfold centeredCauchyLaw
  infer_instance

/-- Centered Gaussian law with *variance* equal to the square of the
standard deviation. Mathlib's `gaussianReal` takes variance, not scale. -/
noncomputable def centeredGaussianLaw (scale : NNReal) : MeasureTheory.Measure Real :=
  ProbabilityTheory.gaussianReal 0 (scale ^ 2)

/-- Reuse Mathlib's canonical Gaussian normalization. -/
instance centeredGaussianLaw_probability (scale : NNReal) :
    MeasureTheory.IsProbabilityMeasure (centeredGaussianLaw scale) := by
  unfold centeredGaussianLaw
  infer_instance

end ECRuntimeMOCO
