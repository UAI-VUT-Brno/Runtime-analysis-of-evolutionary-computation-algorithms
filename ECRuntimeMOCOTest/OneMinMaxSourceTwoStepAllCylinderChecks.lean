import ECRuntimeMOCO.OneMinMaxSourceTwoStepAllCylinder

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @oneMinMax_sourceModel_unrepresentedTwoStepCylinder_zero
#check @oneMinMax_sourceModel_observedTwoStepCylinder_all
example {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : start.Nonempty) (hstartUnique : oneMinMaxWeightUnique start)
    (first second : Finset Nat) :
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) =
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) :=
  oneMinMax_sourceModel_observedTwoStepCylinder_all
    hn start hstart hstartUnique first second
end ECRuntimeMOCOTest
