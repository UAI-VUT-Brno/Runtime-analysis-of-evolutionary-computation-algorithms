import ECRuntimeMOCO.IndependentTranslatedCauchyProduct
import ECRuntimeMOCO.NormalizedContinuousLaws
import Mathlib.MeasureTheory.Constructions.Pi

/-!
C2-B4a: actual source fixed-variation CEP/FEP offspring-batch laws.

Pass A. Zhang--Hu 2015 explicitly specialize their Theorems 14 and 16
and runtime corollaries to constant variation V(sigma_ij)=sigma>0, even
though their general EP Algorithm 1 allows other variation renewals. In
this source-case each parent x_i yields an independent coordinatewise
Gaussian N(x_ij,sigma^2) (CEP) or Cauchy(x_ij,sigma) (FEP) mutant.
The k offspring have DIFFERENT centers x_i: replacing them by a batch
with a single shared center does not formalize the source algorithm.

Construct the source offspring batch as a finite Pi product with one row
per genuine parent and one independent coordinate per parent. Both are
normalized probability measures by Mathlib Gaussian/Cauchy measures and
Measure.pi. This is actual stochastic VARIATION, not a selected population
kernel; 2k-parent/offspring concatenation, correlated joint tournament,
bounded-domain treatment and epsilon-target retention remain OPEN.

Pass B. Reuse certified normalized Gaussian/Cauchy measures and Mathlib
Measure.pi probability. No Gaussian density normalization is re-proved.
UNVERIFIED pending owner-HPC build, theorem-type and axiom audits.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Source CEP: one fixed-scale Gaussian mutant with parent-specific
location and identical strictly positive coordinate standard deviation. -/
noncomputable def epSourceCEPIndividualLaw (d : Nat)
    (parent : RealPoint d) (sigma : NNReal) : Measure (RealPoint d) :=
  Measure.pi (fun j : Fin d => gaussianReal (parent j) (sigma ^ 2))

/-- Source FEP: one fixed-scale Cauchy mutant with parent-specific center. -/
noncomputable def epSourceFEPIndividualLaw (d : Nat)
    (parent : RealPoint d) (sigma : NNReal) : Measure (RealPoint d) :=
  independentTranslatedCauchyLaw d parent sigma

/-- Both normalized individual variation laws are already supplied by
Mathlib's probability construction, without any density approximation. -/
instance epSourceCEPIndividualLaw_probability (d : Nat)
    (parent : RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPIndividualLaw d parent sigma) := by
  unfold epSourceCEPIndividualLaw
  infer_instance

instance epSourceFEPIndividualLaw_probability (d : Nat)
    (parent : RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPIndividualLaw d parent sigma) := by
  exact independentTranslatedCauchyLaw_probability d parent sigma

/-- CEP creates one mutant per parent. Distinct parent locations are
preserved in the product measure, unlike a common-center surrogate. -/
noncomputable def epSourceCEPBatchLaw (k d : Nat)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure (Fin k → RealPoint d) :=
  Measure.pi (fun i : Fin k => epSourceCEPIndividualLaw d (parents i) sigma)

/-- FEP batch: the true k parent-specific independent Cauchy mutants. -/
noncomputable def epSourceFEPBatchLaw (k d : Nat)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure (Fin k → RealPoint d) :=
  Measure.pi (fun i : Fin k => epSourceFEPIndividualLaw d (parents i) sigma)

/-- Source CEP offspring population law has exactly unit mass. -/
theorem epSourceCEPBatchLaw_probability (k d : Nat)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPBatchLaw k d parents sigma) := by
  unfold epSourceCEPBatchLaw
  infer_instance

/-- Source FEP offspring population law has exactly unit mass. -/
theorem epSourceFEPBatchLaw_probability (k d : Nat)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPBatchLaw k d parents sigma) := by
  unfold epSourceFEPBatchLaw
  infer_instance

end ECRuntimeMOCO
