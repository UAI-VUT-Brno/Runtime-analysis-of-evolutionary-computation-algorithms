import ECRuntimeMOCO.OneMinMaxSourceObservedHistory
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxSourceObservedHistory
#check @oneMinMaxSourceObservedPrefix
#check @oneMinMaxSourceObservedHistory_restrict
example {n : Nat} (path : Nat → Finset (ECRuntime.BitString n)) (t : Nat) :
    Preorder.frestrictLe t (oneMinMaxSourceObservedHistory path) =
      oneMinMaxSourceObservedPrefix (Preorder.frestrictLe t path) :=
  oneMinMaxSourceObservedHistory_restrict path t
end ECRuntimeMOCOTest
