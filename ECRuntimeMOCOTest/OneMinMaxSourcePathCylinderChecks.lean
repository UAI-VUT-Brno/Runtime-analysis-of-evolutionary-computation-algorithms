import ECRuntimeMOCO.OneMinMaxSourcePathCylinder

namespace ECRuntimeMOCOTest

open ECRuntimeMOCO

#check @oneMinMax_pathCylinder_eq_recursiveMass
#check @oneMinMax_sourceModel_pathCylinder_eq

example {n : Nat}
    (P : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)))
    (hP : ECRuntime.IsStochastic P) (start : Finset (ECRuntime.BitString n))
    (observations : List (Finset Nat)) :
    ECRuntime.transitionTrajectoryMeasure P hP start
        (ECRuntime.transitionTrajectoryTail observations.length ⁻¹'
          oneMinMaxObservedCylinder observations) =
      ENNReal.ofReal (oneMinMaxObservedFiniteCylinderMass P start observations) :=
  oneMinMax_pathCylinder_eq_recursiveMass P hP start observations

example {n : Nat} (hn : 0 < n) (observations : List (Finset Nat))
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
          oneMinMaxObservedCylinder observations) :=
  oneMinMax_sourceModel_pathCylinder_eq hn observations sourceStart modelStart
    hs hsUnique hm hmUnique hweights

end ECRuntimeMOCOTest
