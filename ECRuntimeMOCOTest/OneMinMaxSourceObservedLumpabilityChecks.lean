import ECRuntimeMOCO.OneMinMaxSourceObservedLumpability
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxSourceObservedRow_lumpable
example {n : Nat} (p q : Finset (ECRuntime.BitString n))
    (hp : p.Nonempty) (hq : q.Nonempty) (hn : 0 < n)
    (huniqueP : oneMinMaxWeightUnique p)
    (huniqueQ : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxSourceObservedRow p nextWeights =
      oneMinMaxSourceObservedRow q nextWeights :=
  oneMinMaxSourceObservedRow_lumpable p q hp hq hn
    huniqueP huniqueQ hweights nextWeights
end ECRuntimeMOCOTest
