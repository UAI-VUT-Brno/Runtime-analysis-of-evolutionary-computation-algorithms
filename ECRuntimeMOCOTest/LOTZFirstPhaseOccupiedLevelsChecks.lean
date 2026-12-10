import ECRuntimeMOCO.LOTZFirstPhaseOccupiedLevels
namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (hunique : ECRuntimeMOCO.lotzLeadingUnique population) :
    population.card ≤ ECRuntimeMOCO.lotzMaxLeadingLevel population + 1 :=
  ECRuntimeMOCO.lotzLeadingUnique_card_le_maxLevel_succ population hunique
end ECRuntimeMOCOTest
