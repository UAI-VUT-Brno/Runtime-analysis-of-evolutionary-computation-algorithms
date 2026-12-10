import ECRuntimeMOCO.LOTZFirstParetoStoppedDeficit
namespace ECRuntimeMOCOTest
example {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hfront : population ∈ ECRuntimeMOCO.lotzFirstParetoTarget) :
    ECRuntimeMOCO.lotzFirstParetoStoppedDeficit population = 0 :=
  ECRuntimeMOCO.lotz_firstParetoStoppedDeficit_zero population hfront

example {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hinv : population.card = 1 ∨
      population ∈ ECRuntimeMOCO.lotzFirstParetoTarget)
    (hweight : ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz
      population next ≠ 0) :
    ECRuntimeMOCO.lotzFirstParetoStoppedDeficit next ≤
      ECRuntimeMOCO.lotzFirstParetoStoppedDeficit population :=
  ECRuntimeMOCO.lotz_firstParetoStoppedDeficit_mono_of_positive_transition
    population next hn hinv hweight

example {n : Nat} (parent : ECRuntime.BitString n)
    (hnotfront : ({parent} : Finset (ECRuntime.BitString n)) ∉
      ECRuntimeMOCO.lotzFirstParetoTarget) :
    0 < ECRuntimeMOCO.lotzFirstParetoStoppedDeficit ({parent} : Finset _) :=
  ECRuntimeMOCO.lotz_firstParetoStoppedDeficit_pos_singleton parent hnotfront

example {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hnotfront : ({parent} : Finset (ECRuntime.BitString n)) ∉
      ECRuntimeMOCO.lotzFirstParetoTarget) :
    (1 / (n : Real) : Real) ≤
      ECRuntimeMOCO.lotzFirstPhaseStrictMaxMass
        ({parent} : Finset (ECRuntime.BitString n)) :=
  ECRuntimeMOCO.lotz_firstPareto_singleton_strictMaxMass_ge
    parent hn hnotfront
end ECRuntimeMOCOTest
