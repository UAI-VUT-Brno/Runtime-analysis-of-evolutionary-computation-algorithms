import ECRuntimeMOCO.OneMinMaxSourceNonemptyClosure

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxSourceStrictSelect_nonempty
#check @oneMinMaxSourceTransitionWeight_nonempty_successor
#check @oneMinMaxSourceTotalTransition_preserves_nonempty

example {n : Nat} (population next : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty)
    (hweight : oneMinMaxSourceTotalTransition population next ≠ 0) :
    next.Nonempty :=
  oneMinMaxSourceTotalTransition_preserves_nonempty population next hpop hweight
end ECRuntimeMOCOTest
