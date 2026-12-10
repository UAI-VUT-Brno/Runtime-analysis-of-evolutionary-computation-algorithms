import ECRuntimeMOCO.LOTZSourceTwoPhaseInvariant

namespace ECRuntimeMOCOTest

example (n : Nat) (parent : ECRuntime.BitString n) :
    ECRuntimeMOCO.lotzSourceTwoPhaseState n
      ({parent} : Finset (ECRuntime.BitString n)) :=
  ECRuntimeMOCO.lotzSourceTwoPhaseState_initial n parent

example {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hpre : (ECRuntimeMOCO.lotz parent).1 +
      (ECRuntimeMOCO.lotz parent).2 < n)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      ({parent} : Finset _) next ≠ 0)
    (hfront : next ∈ ECRuntimeMOCO.lotzFirstParetoTarget) :
    ∃ k : Nat, k ≤ n ∧
      next = ECRuntimeMOCO.canonicalLOTZInterval n k k :=
  ECRuntimeMOCO.lotzSourceTwoPhaseState_first_front_enter
    parent next hn hpre hweight hfront

example (n : Nat) (hn : 0 < n)
    (population next : Finset (ECRuntime.BitString n))
    (hinv : ECRuntimeMOCO.lotzSourceTwoPhaseState n population)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      population next ≠ 0) :
    ECRuntimeMOCO.lotzSourceTwoPhaseState n next :=
  ECRuntimeMOCO.lotzSourceTwoPhaseState_positive_successor
    n hn population next hinv hweight

end ECRuntimeMOCOTest
