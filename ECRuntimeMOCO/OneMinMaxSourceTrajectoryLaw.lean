import ECRuntimeMOCO.OneMinMaxSourceObservedLumpability
import ECRuntime.TransitionKernelMarginals

/-!
# M3-B6v: the actual published Algorithm 1 source Markov path law

Mathematical pass. The original tie-replacing genotype transition matrix is
now a certified total stochastic matrix (B6s), rather than the repository's
reject-equal model. Instantiate the genuine Ionescu--Tulcea path measure with
that source matrix. All finite prefixes are therefore the actual source
chain's trajectory cylinders. The initial population is deterministic here;
next use the certified source-observed strong lumpability (B6u) to identify
its projected *finite-horizon* laws with the formal model, and finally
integrate the published uniform singleton initialization and count the
initial evaluation. This module deliberately does NOT assert source/model
genotype-kernel equality or a completed source runtime theorem.

Lean pass. Reuse `ECRuntime.transitionTrajectoryMeasure`, its already
proved probability instance and the Mathlib `partialTraj` prefix law.
Independent exact-type regression and transitive axiom audit required.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Infinite trajectory measure of the LITERAL published OneMinMax SEMO
algorithm with equal-objective representative replacement. -/
noncomputable def oneMinMaxSourceTrajectoryLaw (n : Nat)
    (start : Finset (ECRuntime.BitString n)) :
    Measure (Nat → Finset (ECRuntime.BitString n)) :=
  ECRuntime.transitionTrajectoryMeasure
    (oneMinMaxSourceTotalTransition (n := n))
    (oneMinMaxSourceTotalTransition_stochastic (n := n)) start

/-- Source trajectory law is a probability, derived from certified source
matrix stochasticity instead of a new assumption about paths. -/
theorem oneMinMaxSourceTrajectoryLaw_probability (n : Nat)
    (start : Finset (ECRuntime.BitString n)) :
    IsProbabilityMeasure (oneMinMaxSourceTrajectoryLaw n start) := by
  unfold oneMinMaxSourceTrajectoryLaw
  infer_instance

/-- Every finite time prefix of the true source law is the corresponding
Mathlib Ionescu--Tulcea `partialTraj` law for the true source matrix. -/
theorem oneMinMaxSourceTrajectoryLaw_prefix (n : Nat)
    (start : Finset (ECRuntime.BitString n)) (t : Nat) :
    (oneMinMaxSourceTrajectoryLaw n start).map
      (Preorder.frestrictLe t) =
      ECRuntime.transitionPrefixMeasure
        (oneMinMaxSourceTotalTransition (n := n))
        (oneMinMaxSourceTotalTransition_stochastic (n := n)) start t := by
  unfold oneMinMaxSourceTrajectoryLaw
  exact ECRuntime.transitionTrajectoryMeasure_map_frestrictLe
    (oneMinMaxSourceTotalTransition (n := n))
    (oneMinMaxSourceTotalTransition_stochastic (n := n)) start t

end ECRuntimeMOCO
