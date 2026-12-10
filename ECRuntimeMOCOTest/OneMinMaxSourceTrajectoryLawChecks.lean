import ECRuntimeMOCO.OneMinMaxSourceTrajectoryLaw
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO MeasureTheory ProbabilityTheory
#check @oneMinMaxSourceTrajectoryLaw
#check @oneMinMaxSourceTrajectoryLaw_probability
#check @oneMinMaxSourceTrajectoryLaw_prefix
example (n : Nat) (start : Finset (ECRuntime.BitString n)) (t : Nat) :
    (oneMinMaxSourceTrajectoryLaw n start).map
      (Preorder.frestrictLe t) =
      ECRuntime.transitionPrefixMeasure
        (oneMinMaxSourceTotalTransition (n := n))
        (oneMinMaxSourceTotalTransition_stochastic (n := n)) start t :=
  oneMinMaxSourceTrajectoryLaw_prefix n start t
end ECRuntimeMOCOTest
