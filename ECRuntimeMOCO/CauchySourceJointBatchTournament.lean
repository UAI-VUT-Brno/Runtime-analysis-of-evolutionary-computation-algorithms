import ECRuntimeMOCO.CauchySourceFixedScaleSelectedPopulation
import ECRuntimeMOCO.CauchySourceTaggedPopulationSize
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
C2-B4e -- genuine fixed-variation offspring/tournament JOINT law.

Pass A. The source's survivor tournament is conditional on the *actual*
Gaussian/Cauchy offspring batch. Retaining only its selected-index marginal
loses the correlation needed to recover the next continuous population. Use
Mathlib's product of the identity kernel and the already certified
batch-conditioned tournament kernel, then bind against the genuine
parent-specific fixed-scale variation law. The resulting sample is the PAIR
(offspring batch, selected index set), not a product of independent marginals.
The two joint laws are probability measures, for the source CEP and FEP.

This closes neither the measurable output-genotype pushforward nor epsilon
absorption. The latter must be proved for the genuine tournament, without
substituting the certified strict unique-minimizer retention theorem.

Pass B. Reuse certified CauchySourceConstantVariationBatch,
CauchySourceFixedScaleSelectedPopulation, and Mathlib Kernel.prod/Kernel.id,
Measure.bind, and probability instances. OWNER HPC CHECKS REQUIRED.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- One genuine source step conditional on the complete offspring batch:
retain both the batch and the result of the actual joint-opponent tournament.
No independence between these two components is assumed. -/
noncomputable def epSourceJointBatchTournamentKernel
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) :
    Kernel (Fin k → RealPoint d)
      ((Fin k → RealPoint d) × Finset (Fin (2 * k))) :=
  Kernel.prod Kernel.id
    (epSourceFixedScaleTournamentKernel k q d
      hadmissible objective hobjective parents)

/-- Conditional joint output remains a probability measure for every
actual offspring batch. -/
instance epSourceJointBatchTournamentKernel_isMarkov
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) :
    IsMarkovKernel (epSourceJointBatchTournamentKernel k q d
      hadmissible objective hobjective parents) := by
  unfold epSourceJointBatchTournamentKernel
  infer_instance

/-- Source CEP one-step JOINT output law, with Gaussian mutation genuinely
coupled to tournament selection through the offspring batch. -/
noncomputable def epSourceCEPJointBatchTournamentLaw
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure ((Fin k → RealPoint d) × Finset (Fin (2 * k))) :=
  (epSourceCEPBatchLaw k d parents sigma).bind
    (epSourceJointBatchTournamentKernel k q d
      hadmissible objective hobjective parents)

/-- Source FEP one-step JOINT output law, using parent-specific independent
Cauchy mutation and the *same batch-dependent* original tournament. -/
noncomputable def epSourceFEPJointBatchTournamentLaw
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure ((Fin k → RealPoint d) × Finset (Fin (2 * k))) :=
  (epSourceFEPBatchLaw k d parents sigma).bind
    (epSourceJointBatchTournamentKernel k q d
      hadmissible objective hobjective parents)

/-- Every CEP joint step has total probability one. -/
theorem epSourceCEPJointBatchTournamentLaw_probability
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPJointBatchTournamentLaw k q d
      hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure (epSourceCEPBatchLaw k d parents sigma) :=
    epSourceCEPBatchLaw_probability k d parents sigma
  unfold epSourceCEPJointBatchTournamentLaw
  infer_instance

/-- Every FEP joint step has total probability one. -/
theorem epSourceFEPJointBatchTournamentLaw_probability
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPJointBatchTournamentLaw k q d
      hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure (epSourceFEPBatchLaw k d parents sigma) :=
    epSourceFEPBatchLaw_probability k d parents sigma
  unfold epSourceFEPJointBatchTournamentLaw
  infer_instance

end ECRuntimeMOCO
