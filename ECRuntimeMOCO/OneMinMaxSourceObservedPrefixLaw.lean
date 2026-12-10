import ECRuntimeMOCO.OneMinMaxSourceObservedHistory

/-!
M3-B6x / Pass A: the original source genotype Ionescu--Tulcea law has
observable finite prefixes obtained by projecting its certified genotype
partialTraj law, without equating source and model genotype processes.
This is the exact probabilistic interface for the subsequent induction from
certified source/model observed-row lumpability to EQUALITY OF ALL observed
finite-cylinder laws.  That final equality is NOT claimed here.

Pass B uses the previously owner-HPC-certified genuine source trajectory
prefix theorem and Mathlib Measure.map_map. Unverified until full gates.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The finite observed history law of the literal source process equals
pushforward of its genuine finite genotype trajectory law. -/
theorem oneMinMaxSourceObservedPrefixLaw_eq (n : Nat)
    (start : Finset (ECRuntime.BitString n)) (t : Nat) :
    (oneMinMaxSourceTrajectoryLaw n start).map
        (fun path => oneMinMaxSourceObservedPrefix
          (Preorder.frestrictLe t path)) =
      (ECRuntime.transitionPrefixMeasure
        (oneMinMaxSourceTotalTransition (n := n))
        (oneMinMaxSourceTotalTransition_stochastic (n := n)) start t).map
          (oneMinMaxSourceObservedPrefix (n := n) (t := t)) := by
  have hobs : Measurable
      (oneMinMaxSourceObservedPrefix (n := n) (t := t)) := by
    classical
    exact measurable_of_finite _
  have hrestrict : Measurable
      (Preorder.frestrictLe t :
        (Nat → Finset (ECRuntime.BitString n)) →
        ((i : Finset.Iic t) → Finset (ECRuntime.BitString n))) :=
    Preorder.measurable_frestrictLe t
  change (oneMinMaxSourceTrajectoryLaw n start).map
      (oneMinMaxSourceObservedPrefix (n := n) (t := t) ∘
        (Preorder.frestrictLe t)) = _
  rw [← Measure.map_map hobs hrestrict]
  rw [oneMinMaxSourceTrajectoryLaw_prefix]

end ECRuntimeMOCO
