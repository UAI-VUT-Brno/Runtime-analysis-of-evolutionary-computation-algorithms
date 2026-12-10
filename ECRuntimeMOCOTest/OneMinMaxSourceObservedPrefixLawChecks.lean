import ECRuntimeMOCO.OneMinMaxSourceObservedPrefixLaw
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory
#check @oneMinMaxSourceObservedPrefixLaw_eq
example (n : Nat) (start : Finset (ECRuntime.BitString n)) (t : Nat) :
    (oneMinMaxSourceTrajectoryLaw n start).map
        (fun path => oneMinMaxSourceObservedPrefix
          (Preorder.frestrictLe t path)) =
      (ECRuntime.transitionPrefixMeasure
        (oneMinMaxSourceTotalTransition (n := n))
        (oneMinMaxSourceTotalTransition_stochastic (n := n)) start t).map
          (oneMinMaxSourceObservedPrefix (n := n) (t := t)) :=
  oneMinMaxSourceObservedPrefixLaw_eq n start t
end ECRuntimeMOCOTest
