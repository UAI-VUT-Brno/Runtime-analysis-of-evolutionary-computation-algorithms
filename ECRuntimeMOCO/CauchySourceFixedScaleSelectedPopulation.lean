import ECRuntimeMOCO.CauchySourceConstantVariationBatch
import ECRuntimeMOCO.CauchyMinimizationPopulationTournament
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# C2-B4b: complete constant-scale mutation plus joint randomized tournament

Mathematical pass. For the genuine k-parent population, each parent generates
one independently centered Gaussian/Cauchy mutant (certified B4a). The 2k
contestants are the old parents followed by their individual mutants. Their
joint-opponent q-tournament law is the already certified actual selection
kernel with the accepted `fitness = -objective` convention. Push the genuine
batch distribution through this Markov kernel using `Measure.bind`; no
independent-survivor or best-k deterministic replacement approximation.

The resulting law is on the k selected *indices*. A further measurable map
from these indices to the surviving continuous population, target absorption
for arbitrary epsilon-optimal populations, and the published hitting-time
inequalities remain open. In particular, strict-minimizer retention alone
is NOT an epsilon-optimal absorption theorem.

Lean pass. Reuse the certified source batch products and tournament kernel;
use `measurable_pi_iff`, `Kernel.measurable` and Markov mass conservation.
Pending independent owner-HPC source/type/axiom certification.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Original parents in the first k slots, their k independent offspring
in the next k slots. No common parent center is introduced. -/
def epSourceFixedScaleContestants (k d : Nat)
    (parents offspring : Fin k → RealPoint d) :
    Fin (2 * k) → RealPoint d := fun i =>
  if h : i.val < k then parents ⟨i.val, h⟩
  else offspring ⟨i.val - k, by omega⟩

/-- Concatenating a fixed parent array with a variable offspring array
is Borel-measurable in the full continuous offspring population. -/
theorem epSourceFixedScaleContestants_measurable (k d : Nat)
    (parents : Fin k → RealPoint d) :
    Measurable (fun offspring : Fin k → RealPoint d =>
      epSourceFixedScaleContestants k d parents offspring) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i.val < k
  · simpa only [epSourceFixedScaleContestants, dif_pos h] using
      (measurable_const : Measurable
        (fun _ : Fin k → RealPoint d => parents ⟨i.val, h⟩))
  · have hindex : i.val - k < k := by
      have hi : i.val < 2 * k := i.isLt
      omega
    simpa only [epSourceFixedScaleContestants, dif_neg h] using
      (measurable_pi_apply (⟨i.val - k, hindex⟩ : Fin k) :
        Measurable (fun offspring : Fin k → RealPoint d =>
          offspring ⟨i.val - k, hindex⟩))

/-- The actual source joint q-opponent selection conditional on an entire
batch of generated offspring, not a collection of independent tournaments. -/
noncomputable def epSourceFixedScaleTournamentKernel
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) :
    Kernel (Fin k → RealPoint d) (Finset (Fin (2 * k))) := by
  let actual := epMinimizationPopulationTournamentKernel k q hadmissible
    objective hobjective
  have hm := epSourceFixedScaleContestants_measurable k d parents
  exact ⟨(fun offspring =>
    actual (epSourceFixedScaleContestants k d parents offspring)),
    (Kernel.measurable actual).comp hm⟩

/-- The real contestant-selection kernel remains a Markov kernel after
conditioning on the fixed source population. -/
instance epSourceFixedScaleTournamentKernel_isMarkov
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) :
    IsMarkovKernel (epSourceFixedScaleTournamentKernel k q d
      hadmissible objective hobjective parents) := by
  refine ⟨fun offspring => ?_⟩
  change IsProbabilityMeasure
    (epMinimizationPopulationTournamentKernel k q hadmissible
      objective hobjective
      (epSourceFixedScaleContestants k d parents offspring))
  infer_instance

/-- The source CEP's complete mutation-then-selection law on survivor
index sets for the true constant-scale Gaussian variation. -/
noncomputable def epSourceCEPSelectedIndicesLaw (k q d : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure (Finset (Fin (2 * k))) :=
  (epSourceCEPBatchLaw k d parents sigma).bind
    (epSourceFixedScaleTournamentKernel k q d
      hadmissible objective hobjective parents)

/-- The source FEP's complete mutation-then-selection law on survivor
index sets for genuine parent-centered independent Cauchy variation. -/
noncomputable def epSourceFEPSelectedIndicesLaw (k q d : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure (Finset (Fin (2 * k))) :=
  (epSourceFEPBatchLaw k d parents sigma).bind
    (epSourceFixedScaleTournamentKernel k q d
      hadmissible objective hobjective parents)

/-- Each complete CEP selected-index row has mass one. -/
theorem epSourceCEPSelectedIndicesLaw_probability (k q d : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPSelectedIndicesLaw k q d
      hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure (epSourceCEPBatchLaw k d parents sigma) :=
    epSourceCEPBatchLaw_probability k d parents sigma
  unfold epSourceCEPSelectedIndicesLaw
  infer_instance

/-- Each complete FEP selected-index row has mass one. -/
theorem epSourceFEPSelectedIndicesLaw_probability (k q d : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPSelectedIndicesLaw k q d
      hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure (epSourceFEPBatchLaw k d parents sigma) :=
    epSourceFEPBatchLaw_probability k d parents sigma
  unfold epSourceFEPSelectedIndicesLaw
  infer_instance

end ECRuntimeMOCO
