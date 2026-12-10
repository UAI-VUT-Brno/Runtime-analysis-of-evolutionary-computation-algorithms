import ECRuntimeMOCO.LOTZFirstParetoStoppedClosure

/-! Exact actual-kernel first-Pareto phase statements, no seeded shortcut. -/
namespace ECRuntimeMOCOTest

example {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hfront : population ∈ ECRuntimeMOCO.lotzFirstParetoTarget)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      population next ≠ 0) :
    next ∈ ECRuntimeMOCO.lotzFirstParetoTarget :=
  ECRuntimeMOCO.lotz_firstParetoTarget_successor
    population next hn hfront hweight

example {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hinv : population.card = 1 ∨
      population ∈ ECRuntimeMOCO.lotzFirstParetoTarget)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      population next ≠ 0) :
    next.card = 1 ∨ next ∈ ECRuntimeMOCO.lotzFirstParetoTarget :=
  ECRuntimeMOCO.lotz_firstPareto_stopped_singleton_closed
    population next hn hinv hweight

end ECRuntimeMOCOTest
