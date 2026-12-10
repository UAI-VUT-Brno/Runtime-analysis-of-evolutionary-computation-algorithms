import ECRuntimeMOCO.LOTZActualGrowthEventMass
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzActualIntervalGrowthMass
#check @lotzActualIntervalGrowthMass_le_four_div
example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    lotzActualIntervalGrowthMass n lo hi ≤
      4 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) :=
  lotzActualIntervalGrowthMass_le_four_div n lo hi hlo hhi hn
end ECRuntimeMOCOTest
