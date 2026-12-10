import ECRuntimeMOCO.LOTZPreParetoSingletonSelect
namespace ECRuntimeMOCOTest
example {n : Nat} (parent child : ECRuntime.BitString n)
    (hcomp : ECRuntimeMOCO.weakDominates (ECRuntimeMOCO.lotz parent) (ECRuntimeMOCO.lotz child) ∨
       ECRuntimeMOCO.weakDominates (ECRuntimeMOCO.lotz child) (ECRuntimeMOCO.lotz parent)) :
    (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.lotz
      ({parent} : Finset (ECRuntime.BitString n)) child).card = 1 :=
  ECRuntimeMOCO.lotz_comparable_select_singleton parent child hcomp
end ECRuntimeMOCOTest
