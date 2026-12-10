import ECRuntimeMOCO.CauchySourceJointBatchTournament
import ECRuntimeMOCO.CauchySourceSelectedTaggedIndividuals

/-!
C2-B4f: measurable identity-preserving selected-population OUTPUT of the
literal fixed-scale CEP/FEP joint offspring-and-tournament law.

PASS A. The actual tournament outcome is a subset of contestant indices,
conditioned on the very offspring batch it is selecting from. The joint law
(B4e, owner-HPC-certified in Proof128) correctly retains that correlation.
A selected population can be represented faithfully by the pair of
(1) the entire 2k contestant genotype array and (2) the chosen survivor
indices. The pair retains *identity* and multiplicity even if real-valued
coordinates coincide. The output below is a measurable map of the JOINT
law, never a product of two independently sampled marginals. The unused
contestant coordinates are harmless redundant information in this faithful
representation; a future k-tuple or indexed-survivor projection must be
proved separately. This is not an epsilon-optimal absorption theorem.

PASS B. Use the previously certified source contestant concatenation,
Mathlib's product measurability and Measure.isProbabilityMeasure_map.
No new stochastic, independence, or compact-domain axiom is introduced.
OWNER HPC COMPILATION, EXACT TYPE AND TRANSITIVE AXIOM AUDIT REQUIRED.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Faithful full-contestant array plus the precise selected-index mask.
Surviving genotypes are exactly those at selected indices in the array. -/
def epSourceSelectedPopulationOutput (k d : Nat)
    (parents : Fin k → RealPoint d) :
    ((Fin k → RealPoint d) × Finset (Fin (2 * k))) →
      ((Fin (2 * k) → RealPoint d) × Finset (Fin (2 * k))) :=
  fun pair =>
    (epSourceFixedScaleContestants k d parents pair.1, pair.2)

/-- The source selected population output is Borel measurable, with a finite
index mask and the original continuous genotype coordinates. -/
theorem epSourceSelectedPopulationOutput_measurable (k d : Nat)
    (parents : Fin k → RealPoint d) :
    Measurable (epSourceSelectedPopulationOutput k d parents) := by
  have hgen : Measurable (fun pair :
      (Fin k → RealPoint d) × Finset (Fin (2 * k)) =>
        epSourceFixedScaleContestants k d parents pair.1) :=
    (epSourceFixedScaleContestants_measurable k d parents).comp measurable_fst
  have hmask : Measurable (fun pair :
      (Fin k → RealPoint d) × Finset (Fin (2 * k)) => pair.2) :=
    measurable_snd
  exact hgen.prodMk hmask

/-- True fixed-variation CEP output distribution on the identity-preserving
population representation. The tournament still depends on the same batch. -/
noncomputable def epSourceCEPSelectedPopulationOutputLaw
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure ((Fin (2 * k) → RealPoint d) × Finset (Fin (2 * k))) :=
  (epSourceCEPJointBatchTournamentLaw k q d hadmissible
    objective hobjective parents sigma).map
      (epSourceSelectedPopulationOutput k d parents)

/-- True fixed-variation FEP output distribution, with each Cauchy mutant
centered on its own parent and the unchanged randomized source tournament. -/
noncomputable def epSourceFEPSelectedPopulationOutputLaw
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    Measure ((Fin (2 * k) → RealPoint d) × Finset (Fin (2 * k))) :=
  (epSourceFEPJointBatchTournamentLaw k q d hadmissible
    objective hobjective parents sigma).map
      (epSourceSelectedPopulationOutput k d parents)

/-- Measurable pushforward of the genuine dependent CEP joint law preserves
unit mass; no assumption of independent offspring and selected indices. -/
theorem epSourceCEPSelectedPopulationOutputLaw_probability
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceCEPSelectedPopulationOutputLaw
      k q d hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure
      (epSourceCEPJointBatchTournamentLaw k q d hadmissible
        objective hobjective parents sigma) :=
    epSourceCEPJointBatchTournamentLaw_probability
      k q d hadmissible objective hobjective parents sigma
  unfold epSourceCEPSelectedPopulationOutputLaw
  exact Measure.isProbabilityMeasure_map
    (epSourceSelectedPopulationOutput_measurable k d parents).aemeasurable

/-- Genuine dependent FEP output similarly preserves unit mass. -/
theorem epSourceFEPSelectedPopulationOutputLaw_probability
    (k q d : Nat) (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : RealPoint d → Real) (hobjective : Measurable objective)
    (parents : Fin k → RealPoint d) (sigma : NNReal) :
    IsProbabilityMeasure (epSourceFEPSelectedPopulationOutputLaw
      k q d hadmissible objective hobjective parents sigma) := by
  letI : IsProbabilityMeasure
      (epSourceFEPJointBatchTournamentLaw k q d hadmissible
        objective hobjective parents sigma) :=
    epSourceFEPJointBatchTournamentLaw_probability
      k q d hadmissible objective hobjective parents sigma
  unfold epSourceFEPSelectedPopulationOutputLaw
  exact Measure.isProbabilityMeasure_map
    (epSourceSelectedPopulationOutput_measurable k d parents).aemeasurable

end ECRuntimeMOCO
