import ECRuntimeMOCO.RudolphSourceElitistSelection
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# C1-B4e — source (1+1) mutation followed by real elitist acceptance

Pass A: For a measurable minimization objective f and a genuine state-dependent
Markov mutation kernel M(x,dy), Rudolph's source selector
S_f(x,y) = (if f(y) <= f(x) then y else x) induces the kernel
K(x,B) = M(x, {y | S_f(x,y) in B}).  Joint measurability of S_f and the
parameter-dependent measurable-preimage theorem for *s-finite* kernels give
the full (state-dependent) kernel property.  Each row is a probability because
M(x,-) is a probability and measurable pushforward preserves its total mass.

A target A={f <= threshold} is absorbing under K; outside A, K(x,A)
>= M(x,A).  These are the actual algorithm's selector facts, NOT an
unjustified uniform positive lower bound for the mutation law.  The next
critical source obligation is a verified uniform lower bound for M(x,A),
using Rudolph's particular mutation assumptions, then instantiation of his
complete-convergence theorem with the already certified path infrastructure.

Pass B: reuse the Proof115-certified source selector, Mathlib's
`Kernel.measurable_kernel_prodMk_left` (which handles dependent preimages),
`Measure.map_apply`, and the normalized Markov-kernel interfaces.  No new
axioms or independent-offspring assumptions.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Source elitist acceptance is jointly measurable in the incumbent and
mutant; the dependence on the incumbent cannot be discarded. -/
theorem rudolphSourceElitistSelect_joint_measurable
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) :
    Measurable (fun xy : State × State =>
      rudolphSourceElitistSelect f xy.1 xy.2) := by
  classical
  have hs : MeasurableSet {xy : State × State | f xy.2 ≤ f xy.1} :=
    measurableSet_le (hf.comp measurable_snd) (hf.comp measurable_fst)
  exact Measurable.ite hs measurable_snd measurable_fst

/-- The genuine state-dependent mutate-then-select kernel for Rudolph's
source elitist minimization rule, with the mutation law *not* simplified. -/
noncomputable def rudolphSourceMutationSelectionKernel
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation] :
    Kernel State State := by
  classical
  refine ⟨(fun x => Measure.map (rudolphSourceElitistSelect f x)
    (mutation x)), ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let t : Set (State × State) :=
    {xy | rudolphSourceElitistSelect f xy.1 xy.2 ∈ s}
  have ht : MeasurableSet t :=
    (rudolphSourceElitistSelect_joint_measurable f hf) hs
  have hm : Measurable (fun x : State => mutation x (Prod.mk x ⁻¹' t)) :=
    Kernel.measurable_kernel_prodMk_left ht
  have heq : (fun x : State =>
      (Measure.map (rudolphSourceElitistSelect f x) (mutation x)) s) =
      (fun x : State => mutation x (Prod.mk x ⁻¹' t)) := by
    funext x
    rw [Measure.map_apply (rudolphSourceElitistSelect_measurable f hf x) hs]
    rfl
  rw [heq]
  exact hm

@[simp] theorem rudolphSourceMutationSelectionKernel_apply
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation]
    (x : State) :
    rudolphSourceMutationSelectionKernel f hf mutation x =
      Measure.map (rudolphSourceElitistSelect f x) (mutation x) := rfl

/-- Unlike a mere family of probabilities, the source operator is now
proved to be a normalized *measurable* Markov kernel. -/
instance rudolphSourceMutationSelectionKernel_isMarkov
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation] :
    IsMarkovKernel (rudolphSourceMutationSelectionKernel f hf mutation) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [rudolphSourceMutationSelectionKernel_apply]
  rw [Measure.map_apply (rudolphSourceElitistSelect_measurable f hf x)
    MeasurableSet.univ]
  simpa only [Set.preimage_univ] using
    (measure_univ : mutation x Set.univ = 1)

/-- The true mutate-then-select kernel preserves any sublevel target as
an absorbing set; this is not imposed as an additional Markov assumption. -/
theorem rudolphSourceMutationSelectionKernel_absorbing
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation]
    (threshold : Real) (x : State) (hx : f x ≤ threshold) :
    rudolphSourceMutationSelectionKernel f hf mutation x
      {y : State | f y ≤ threshold} = 1 := by
  rw [rudolphSourceMutationSelectionKernel_apply]
  exact rudolphSourceElitistSelect_absorption_probability
    f hf threshold x hx (mutation x)

/-- The exact source selector never reduces an outsider's mutation-entry
mass.  Uniform positive accessibility remains to be established for the
source mutation mechanism; it is NOT smuggled into this theorem. -/
theorem rudolphSourceMutationSelectionKernel_entry_ge_mutation
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f)
    (mutation : Kernel State State) [IsMarkovKernel mutation]
    (threshold : Real) (x : State) (hx : ¬ f x ≤ threshold) :
    mutation x {y : State | f y ≤ threshold} ≤
      rudolphSourceMutationSelectionKernel f hf mutation x
        {y : State | f y ≤ threshold} := by
  rw [rudolphSourceMutationSelectionKernel_apply]
  exact rudolphSourceElitistSelect_entry_ge_mutation
    f hf threshold x hx (mutation x)

end ECRuntimeMOCO
