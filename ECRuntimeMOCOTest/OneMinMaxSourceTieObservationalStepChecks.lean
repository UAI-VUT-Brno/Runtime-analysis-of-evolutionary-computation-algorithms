import ECRuntimeMOCO.OneMinMaxSourceTieObservationalStep

-- The exact-type regression embeds a noncomputable finite filter.
attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

#check @oneMinMaxSourceStrictSelect_eq_filter_insert
#check @oneMinMaxSourceStrictSelect_weights_step
#check @oneMinMax_sourceStrictSelect_observationally_eq_semoSelect

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    oneMinMaxSourceStrictSelect population child =
      insert child (population.filter (fun parent =>
        ¬ weakDominates (oneMinMax child) (oneMinMax parent))) :=
  oneMinMaxSourceStrictSelect_eq_filter_insert population child

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights (oneMinMaxSourceStrictSelect population child) =
      insert (ECRuntime.oneCount child) (representedWeights population) :=
  oneMinMaxSourceStrictSelect_weights_step population child

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights (oneMinMaxSourceStrictSelect population child) =
      representedWeights (semoSelect oneMinMax population child) :=
  oneMinMax_sourceStrictSelect_observationally_eq_semoSelect population child

end ECRuntimeMOCOTest
