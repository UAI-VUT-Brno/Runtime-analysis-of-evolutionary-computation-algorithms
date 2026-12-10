import ECRuntimeMOCO.OneMinMaxSourceFiniteObservedCylinder

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMaxObservedFiniteCylinderMass
#check @oneMinMax_sourceModel_observedFiniteCylinderMass_eq
example {n : Nat} (hn : 0 < n)
    (observations : List (Finset Nat))
    (sourceStart modelStart : Finset (ECRuntime.BitString n))
    (hs : sourceStart.Nonempty) (hsUnique : oneMinMaxWeightUnique sourceStart)
    (hm : modelStart.Nonempty) (hmUnique : oneMinMaxWeightUnique modelStart)
    (hweights : representedWeights sourceStart = representedWeights modelStart) :
    oneMinMaxObservedFiniteCylinderMass
      (oneMinMaxSourceTotalTransition (n := n)) sourceStart observations =
    oneMinMaxObservedFiniteCylinderMass
      (semoTotalTransition oneMinMax) modelStart observations :=
  oneMinMax_sourceModel_observedFiniteCylinderMass_eq
    hn observations sourceStart modelStart
    hs hsUnique hm hmUnique hweights
end ECRuntimeMOCOTest
