import ECRuntimeMOCO.LOTZSourceTrajectoryGeometricTail

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSEMO_valid_trajectory_fullFront_geometric_tail
example (n : Nat) (hn : 0 < n) (r : Nat)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.runtimeTailMass
      (ECRuntime.transitionTrajectoryMeasure
        (semoTotalTransition lotz)
        (semoTotalTransition_stochastic lotz) population)
      (ECRuntime.transitionTrajectoryFirstHittingTime
        lotzFullCanonicalTarget population)
      ((r * (6 * (n + 1) ^ 3) : Nat) : ENNReal) ≤
      ENNReal.ofReal (((1 : Real) / 2) ^ r) :=
  lotzSEMO_valid_trajectory_fullFront_geometric_tail
    n hn r population hvalid
end ECRuntimeMOCOTest
