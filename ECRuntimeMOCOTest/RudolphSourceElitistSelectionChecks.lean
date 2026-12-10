import ECRuntimeMOCO.RudolphSourceElitistSelection

open MeasureTheory
namespace ECRuntimeMOCOTest

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (x : State) :
    Measurable (ECRuntimeMOCO.rudolphSourceElitistSelect f x) :=
  ECRuntimeMOCO.rudolphSourceElitistSelect_measurable f hf x

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (threshold : Real)
    (x : State) (hx : ¬ f x ≤ threshold) (mutation : Measure State) :
    mutation {y : State | f y ≤ threshold} ≤
      (mutation.map (ECRuntimeMOCO.rudolphSourceElitistSelect f x))
        {y : State | f y ≤ threshold} :=
  ECRuntimeMOCO.rudolphSourceElitistSelect_entry_ge_mutation
    f hf threshold x hx mutation

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (threshold : Real)
    (x : State) (hx : f x ≤ threshold)
    (mutation : Measure State) [IsProbabilityMeasure mutation] :
    (mutation.map (ECRuntimeMOCO.rudolphSourceElitistSelect f x))
      {y : State | f y ≤ threshold} = 1 :=
  ECRuntimeMOCO.rudolphSourceElitistSelect_absorption_probability
    f hf threshold x hx mutation

end ECRuntimeMOCOTest
