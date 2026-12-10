import ECRuntimeMOCO.RudolphActualCompleteConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# C1-B4d — source 1996 (1+1) elitist selection: measurable target laws

Pass A. In Section IV, equation (5) of Rudolph (ICEC 1996), the proposed
offspring y replaces incumbent x exactly if f(y) ≤ f(x). Here f is a
measurable REAL objective to be minimized on an arbitrary measurable
search space, and the epsilon-optimal region is a measurable sublevel
set {z | f(z) ≤ threshold}. A selected successor cannot leave the
sublevel set when x is already inside it. If x is outside, every mutant
y inside the sublevel set must be accepted, hence the selected-successor
probability of entry is at least the mutation probability of entry.

These are the source-specific operator hypotheses missing from the generic
Rudolph trajectory convergence theorem. The result is mathematical and
holds for the *real source selection rule* on arbitrary measurable spaces;
it does not assume a uniform mutation probability or a surrogate kernel.

Pass B. Use Mathlib measurable_ite and Measure.map_apply/measure_mono.
Constructing the joint state-dependent Markov kernel, proving uniform
mutation minorization from a concrete variation law, and instantiating
the source complete-convergence Theorem 1/2 remain separate obligations.
-/

open MeasureTheory
namespace ECRuntimeMOCO

/-- Original 1996 source elitist acceptance: keep the incumbent if the
mutation worsens its objective, otherwise accept the mutant. -/
noncomputable def rudolphSourceElitistSelect {State : Type*}
    (f : State → Real) (x y : State) : State :=
  if f y ≤ f x then y else x

/-- The source elitist selection is measurable in the mutant for a fixed
incumbent when the minimization objective is measurable. -/
theorem rudolphSourceElitistSelect_measurable
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (x : State) :
    Measurable (rudolphSourceElitistSelect f x) := by
  classical
  have hs : MeasurableSet {y : State | f y ≤ f x} :=
    measurableSet_le hf measurable_const
  exact Measurable.ite hs measurable_id measurable_const

/-- When the incumbent is epsilon-optimal, *every* mutation outcome
leaves the source elitist successor epsilon-optimal. -/
theorem rudolphSourceElitistSelect_target_absorbing
    {State : Type*} (f : State → Real) (threshold : Real)
    (x y : State) (hx : f x ≤ threshold) :
    f (rudolphSourceElitistSelect f x y) ≤ threshold := by
  classical
  by_cases hy : f y ≤ f x
  · simp only [rudolphSourceElitistSelect, if_pos hy]
    exact hy.trans hx
  · simpa only [rudolphSourceElitistSelect, if_neg hy] using hx

/-- A mutation already inside the epsilon-optimal set is accepted
whenever the incumbent is outside: no artificial target retention rule. -/
theorem rudolphSourceElitistSelect_enters_target
    {State : Type*} (f : State → Real) (threshold : Real)
    (x y : State) (hx : ¬ f x ≤ threshold) (hy : f y ≤ threshold) :
    f (rudolphSourceElitistSelect f x y) ≤ threshold := by
  have hbetter : f y ≤ f x :=
    (hy.trans_lt (lt_of_not_ge hx)).le
  simp only [rudolphSourceElitistSelect, if_pos hbetter]
  exact hy

/-- Genuine state-specific elitist selection cannot reduce the mutation
mass of the epsilon-optimal sublevel when starting outside that sublevel. -/
theorem rudolphSourceElitistSelect_entry_ge_mutation
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (threshold : Real)
    (x : State) (hx : ¬ f x ≤ threshold)
    (mutation : Measure State) :
    mutation {y : State | f y ≤ threshold} ≤
      (mutation.map (rudolphSourceElitistSelect f x))
        {y : State | f y ≤ threshold} := by
  have htarget : MeasurableSet {y : State | f y ≤ threshold} :=
    measurableSet_le hf measurable_const
  rw [Measure.map_apply (rudolphSourceElitistSelect_measurable f hf x) htarget]
  apply measure_mono
  intro y hy
  exact rudolphSourceElitistSelect_enters_target f threshold x y hx hy

/-- A genuine probabilistic mutation followed by the source elitist
selector stays in every epsilon-optimal sublevel with probability one,
provided the incumbent is already in it. -/
theorem rudolphSourceElitistSelect_absorption_probability
    {State : Type*} [MeasurableSpace State]
    (f : State → Real) (hf : Measurable f) (threshold : Real)
    (x : State) (hx : f x ≤ threshold)
    (mutation : Measure State) [IsProbabilityMeasure mutation] :
    (mutation.map (rudolphSourceElitistSelect f x))
      {y : State | f y ≤ threshold} = 1 := by
  have htarget : MeasurableSet {y : State | f y ≤ threshold} :=
    measurableSet_le hf measurable_const
  rw [Measure.map_apply (rudolphSourceElitistSelect_measurable f hf x) htarget]
  have hall : {y : State | f (rudolphSourceElitistSelect f x y) ≤ threshold} =
      Set.univ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact rudolphSourceElitistSelect_target_absorbing f threshold x y hx
  change mutation {y : State | f (rudolphSourceElitistSelect f x y) ≤ threshold} = 1
  rw [hall]
  exact measure_univ

end ECRuntimeMOCO
