import ECRuntimeMOCO.RudolphSourceMutationSelectionKernel

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCOTest

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) :
    Measurable (fun xy : State × State =>
      ECRuntimeMOCO.rudolphSourceElitistSelect f xy.1 xy.2) :=
  ECRuntimeMOCO.rudolphSourceElitistSelect_joint_measurable f hf

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation] :
    IsMarkovKernel
      (ECRuntimeMOCO.rudolphSourceMutationSelectionKernel f hf mutation) :=
  inferInstance

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation]
    (threshold : Real) (x : State) (hx : f x ≤ threshold) :
    ECRuntimeMOCO.rudolphSourceMutationSelectionKernel f hf mutation x
      {y : State | f y ≤ threshold} = 1 :=
  ECRuntimeMOCO.rudolphSourceMutationSelectionKernel_absorbing
    f hf mutation threshold x hx

example {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation]
    (threshold : Real) (x : State) (hx : ¬ f x ≤ threshold) :
    mutation x {y : State | f y ≤ threshold} ≤
      ECRuntimeMOCO.rudolphSourceMutationSelectionKernel f hf mutation x
        {y : State | f y ≤ threshold} :=
  ECRuntimeMOCO.rudolphSourceMutationSelectionKernel_entry_ge_mutation
    f hf mutation threshold x hx

end ECRuntimeMOCOTest
