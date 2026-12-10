import ECRuntimeMOCO.LOTZActualIntervalDriftBudget
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSourceLowerPotential
#check @lotzSourceLowerPotential_drop
#check @lotzActualInterval_expected_potential_drop_le_one
example (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card -
        lotzSourceLowerPotential n next.card) *
        semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next) ≤ 1 :=
  lotzActualInterval_expected_potential_drop_le_one n lo hi hlo hhi hn
end ECRuntimeMOCOTest
