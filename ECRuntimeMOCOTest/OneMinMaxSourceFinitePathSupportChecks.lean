import ECRuntimeMOCO.OneMinMaxSourceFinitePathSupport

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMax_sourceFinitePath_preserves_valid

example {n : Nat} (t : Nat)
    (start : Finset (ECRuntime.BitString n))
    (hpop : start.Nonempty) (hunique : oneMinMaxWeightUnique start)
    (path : ECRuntime.FiniteTrajectory
      (Finset (ECRuntime.BitString n)) t)
    (hmass : ECRuntime.finiteTrajectoryWeight
      (oneMinMaxSourceTotalTransition (n := n)) t start path ≠ 0) :
    ∀ i : Fin t, (path i).Nonempty ∧
      oneMinMaxWeightUnique (path i) :=
  oneMinMax_sourceFinitePath_preserves_valid
    t start hpop hunique path hmass
end ECRuntimeMOCOTest
