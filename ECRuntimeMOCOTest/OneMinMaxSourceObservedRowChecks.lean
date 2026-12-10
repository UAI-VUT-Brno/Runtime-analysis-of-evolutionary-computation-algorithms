import ECRuntimeMOCO.OneMinMaxSourceObservedRow
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxSourceObservedRow
#check @oneMinMaxSourceObservedRow_eq_actual
#check @oneMinMaxSourceObservedRow_eq_choice
example {n : Nat} (p : Finset (ECRuntime.BitString n))
    (w : Finset Nat) (hp : p.Nonempty) (hn : 0 < n) :
    oneMinMaxSourceObservedRow p w = oneMinMaxActualProjectedTransition p w :=
  oneMinMaxSourceObservedRow_eq_actual p w hp hn
end ECRuntimeMOCOTest
