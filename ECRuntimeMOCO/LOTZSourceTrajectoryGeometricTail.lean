import ECRuntimeMOCO.LOTZSourceGeometricBlockTail
import ECRuntime.LevelExitTrajectory
import ECRuntime.MultiplicativeDriftTail
import Mathlib

/-!
M2-B5z: path-space geometric hitting-time tail for the genuine source process.

Pass A. B5y proves uniform finite-level survival on the genuine genotype-level
SEMO matrix. The certified ECRuntime.LevelExitTrajectory theorem identifies
that recursion *exactly* with the strict natural-threshold tail mass of the
conventional first hitting time under the Ionescu--Tulcea path measure. This
transfers every geometric block-survival estimate to the original time-zero
trajectory; it does NOT assume independent blocks, or replace a hitting event
by an expectation.

Pass B. Import the verified source-kernel B5y bound and the pre-existing,
independently certified path-space tail-mass equality. The target is the
actual canonical LOTZ full-front event. This bounds late completion,
whereas the paper's Lemma 2 bounds early completion.
-/

open MeasureTheory ProbabilityTheory
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The true time-zero SEMO trajectory has a geometric strict hitting-time
tail from every valid archive; neither a surrogate trajectory nor an
independence assumption occurs in the statement. -/
theorem lotzSEMO_valid_trajectory_fullFront_geometric_tail
    (n : Nat) (hn : 0 < n) (r : Nat)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.runtimeTailMass
      (ECRuntime.transitionTrajectoryMeasure
        (semoTotalTransition lotz)
        (semoTotalTransition_stochastic lotz) population)
      (ECRuntime.transitionTrajectoryFirstHittingTime
        lotzFullCanonicalTarget population)
      ((r * (6 * (n + 1) ^ 3) : Nat) : ENNReal) ≤
      ENNReal.ofReal (((1 : Real) / 2) ^ r) := by
  classical
  have hfinite := lotzSEMO_valid_geometricBlock_survival_le
    n hn r population hvalid
  have hmass := ECRuntime.transitionTrajectoryLevelExit_tailMass_eq_finiteLevelSurvival
    (semoTotalTransition lotz) (lotzFullCanonicalTargetᶜ)
    (semoTotalTransition_stochastic lotz) population
    (r * (6 * (n + 1) ^ 3))
  have htail :
      ENNReal.ofReal
          (ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
            lotzFullCanonicalTargetᶜ (r * (6 * (n + 1) ^ 3)) population) ≤
        ENNReal.ofReal (((1 : Real) / 2) ^ r) :=
    ENNReal.ofReal_le_ofReal hfinite
  have hident :
      ECRuntime.runtimeTailMass
          (ECRuntime.transitionTrajectoryMeasure
            (semoTotalTransition lotz)
            (semoTotalTransition_stochastic lotz) population)
          (ECRuntime.transitionTrajectoryFirstHittingTime
            lotzFullCanonicalTarget population)
          ((r * (6 * (n + 1) ^ 3) : Nat) : ENNReal) =
        ENNReal.ofReal
          (ECRuntime.finiteLevelSurvival (semoTotalTransition lotz)
            lotzFullCanonicalTargetᶜ (r * (6 * (n + 1) ^ 3)) population) := by
    have htarget : (lotzFullCanonicalTarget (n := n))ᶜᶜ = lotzFullCanonicalTarget :=
      compl_compl _
    have hhitting := ECRuntime.transitionTrajectoryFirstHittingTime_congr_set
      _ _ htarget population
    rw [hhitting] at hmass
    exact hmass
  exact hident.le.trans htail

end ECRuntimeMOCO
