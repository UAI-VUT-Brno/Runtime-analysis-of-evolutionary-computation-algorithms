import ECRuntimeMOCO.LOTZSourceTwoPhasePreFrontDrift
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSourceTwoPhasePotential
#check @lotzSourceTwoPhasePotential_nonneg
#check @lotzSourceTwoPhasePotential_preFront_successor_eq
#check @lotzSourceTwoPhasePotential_preFront_drift_zero
example {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz ({parent} : Finset _) next *
        (lotzSourceTwoPhasePotential n ({parent} : Finset _) -
          lotzSourceTwoPhasePotential n next)) = 0 :=
  lotzSourceTwoPhasePotential_preFront_drift_zero parent hn hpre
end ECRuntimeMOCOTest
