import ECRuntimeMOCO.OneMinMaxSourceTwoStepObservedCylinder

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMax_sourceModel_observedTwoStepCylinder_eq
example {n : Nat} (hn : 0 < n)
    (start anchor : Finset (ECRuntime.BitString n))
    (hstart : start.Nonempty) (hstartUnique : oneMinMaxWeightUnique start)
    (hanchor : anchor.Nonempty) (hanchorUnique : oneMinMaxWeightUnique anchor)
    (first second : Finset Nat)
    (hanchorWeights : representedWeights anchor = first) :
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) =
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) :=
  oneMinMax_sourceModel_observedTwoStepCylinder_eq
    hn start anchor hstart hstartUnique hanchor hanchorUnique
    first second hanchorWeights
end ECRuntimeMOCOTest
