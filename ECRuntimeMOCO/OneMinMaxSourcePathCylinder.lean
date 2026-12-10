import ECRuntimeMOCO.OneMinMaxSourceFiniteObservedCylinder
import ECRuntimeMOCO.OneMinMaxSourceTrajectoryLaw
import ECRuntime.GenericFiniteCylinderMarginal
import ECRuntime.LeadingOnesExactStayBranch

open scoped BigOperators

namespace ECRuntimeMOCO

/-- Restrict a finite post-initial genotype path to a prescribed ordered list
of represented weight sets. -/
def oneMinMaxObservedCylinder {n : Nat} (observations : List (Finset Nat)) :
    Set (ECRuntime.FiniteTrajectory (Finset (ECRuntime.BitString n)) observations.length) :=
  {path | List.ofFn (fun j => representedWeights (path j)) = observations}

private theorem observedCylinder_setWeight_eq_mass {n : Nat}
    (P : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)))
    (observations : List (Finset Nat)) (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.finiteTrajectorySetWeight P observations.length start
        (oneMinMaxObservedCylinder observations) =
      oneMinMaxObservedFiniteCylinderMass P start observations := by
  classical
  induction observations generalizing start with
  | nil =>
      simp [ECRuntime.finiteTrajectorySetWeight, oneMinMaxObservedCylinder,
        ECRuntime.finiteTrajectoryWeight, oneMinMaxObservedFiniteCylinderMass]
  | cons observed later ih =>
      unfold ECRuntime.finiteTrajectorySetWeight
      change (∑ path : ECRuntime.FiniteTrajectory _ (later.length + 1),
        if path ∈ oneMinMaxObservedCylinder (observed :: later) then
          ECRuntime.finiteTrajectoryWeight P (later.length + 1) start path else 0) = _
      rw [ECRuntime.sum_finiteTrajectory_succ later.length, oneMinMaxObservedFiniteCylinderMass]
      apply Finset.sum_congr rfl
      intro next _
      by_cases hw : representedWeights next = observed
      · rw [if_pos hw, ← ih next, ECRuntime.finiteTrajectorySetWeight, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro tail _
        have hmem : Fin.cons next tail ∈ oneMinMaxObservedCylinder (observed :: later) ↔
            tail ∈ oneMinMaxObservedCylinder later := by
          let path : ECRuntime.FiniteTrajectory (Finset (ECRuntime.BitString n))
              (later.length + 1) := Fin.cons next tail
          change List.ofFn (fun j => representedWeights (path j)) =
            observed :: later ↔ List.ofFn (fun j => representedWeights (tail j)) = later
          simp [path, List.ofFn_succ, hw]
        simp only [hmem, ECRuntime.finiteTrajectoryWeight_cons, mul_ite, mul_zero]
      · simp [oneMinMaxObservedCylinder, List.ofFn_succ, hw]

/-- The recursive observation mass is the measure of the corresponding
post-initial cylinder under the genuine Ionescu–Tulcea trajectory. -/
theorem oneMinMax_pathCylinder_eq_recursiveMass {n : Nat}
    (P : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)))
    (hP : ECRuntime.IsStochastic P) (start : Finset (ECRuntime.BitString n))
    (observations : List (Finset Nat)) :
    ECRuntime.transitionTrajectoryMeasure P hP start
        (ECRuntime.transitionTrajectoryTail observations.length ⁻¹'
          oneMinMaxObservedCylinder observations) =
      ENNReal.ofReal (oneMinMaxObservedFiniteCylinderMass P start observations) := by
  rw [ECRuntime.proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure
      P hP start observations.length _ (Set.to_countable _).measurableSet,
    ECRuntime.finiteTrajectoryMeasure_apply_eq_ofReal_setWeight,
    observedCylinder_setWeight_eq_mass]

/-- The genuine source and model trajectories assign the same probability to
every ordered post-initial weight cylinder from matched valid archives. -/
theorem oneMinMax_sourceModel_pathCylinder_eq {n : Nat} (hn : 0 < n)
    (observations : List (Finset Nat))
    (sourceStart modelStart : Finset (ECRuntime.BitString n))
    (hs : sourceStart.Nonempty) (hsUnique : oneMinMaxWeightUnique sourceStart)
    (hm : modelStart.Nonempty) (hmUnique : oneMinMaxWeightUnique modelStart)
    (hweights : representedWeights sourceStart = representedWeights modelStart) :
    oneMinMaxSourceTrajectoryLaw n sourceStart
        (ECRuntime.transitionTrajectoryTail observations.length ⁻¹'
          oneMinMaxObservedCylinder observations) =
      ECRuntime.transitionTrajectoryMeasure (semoTotalTransition oneMinMax)
        (semoTotalTransition_stochastic oneMinMax) modelStart
        (ECRuntime.transitionTrajectoryTail observations.length ⁻¹'
          oneMinMaxObservedCylinder observations) := by
  unfold oneMinMaxSourceTrajectoryLaw
  rw [oneMinMax_pathCylinder_eq_recursiveMass, oneMinMax_pathCylinder_eq_recursiveMass,
    oneMinMax_sourceModel_observedFiniteCylinderMass_eq hn observations sourceStart modelStart
      hs hsUnique hm hmUnique hweights]

end ECRuntimeMOCO
