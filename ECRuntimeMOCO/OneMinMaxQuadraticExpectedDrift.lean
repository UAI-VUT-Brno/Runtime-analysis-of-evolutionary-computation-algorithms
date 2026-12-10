import ECRuntimeMOCO.OneMinMaxQuadraticBudget
import ECRuntimeMOCO.OneMinMaxStateDependentDrift

/-!
# M3 / Stage 613: stochastic drift of the quadratic waiting-time budget

Stage 608 established the exact cost decrease for each accepted expansion.
Here the genuine finite-state SEMO transition matrix is summed over *all*
next populations. The resulting drift is the current population-size charge
multiplied by the actual total discovery probability. The current-cardinality
success bound makes this drift at least one on valid, incomplete states.
The global runtime certificate will additionally require a nonnegative
zero-at-completion guarded budget and an invariant argument.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Exact expected quadratic-budget progress under the actual uniform-SEMO
transition matrix; no independent-event or constant population-size
approximation. -/
theorem oneMinMaxQuadraticBudget_drift_eq_expansion {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        oneMinMaxQuadraticBudget n next.card) population =
    oneMinMaxExpansionMass population *
      ((n : Real) * (population.card : Real)) := by
  classical
  rw [driftAt_eq_sum_weighted_decrease
    (semoTotalTransition oneMinMax)
    (semoTotalTransition_stochastic oneMinMax)
    (fun next : Finset (ECRuntime.BitString n) =>
      oneMinMaxQuadraticBudget n next.card) population]
  unfold oneMinMaxExpansionMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro next _
  rw [semoTotalTransition_valid_row oneMinMax population next hpop hn]
  by_cases hz : semoTransitionWeight oneMinMax population next = 0
  · simp [hz]
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hz
  let child : ECRuntime.BitString n := oneBitOffspring parent index
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · obtain ⟨old, hold, heqweight⟩ := Finset.mem_image.mp hseen
    have hreject : semoSelect oneMinMax population child = population :=
      oneMinMaxPopulation_rejects_existing_weight population child
        ⟨old, hold, heqweight⟩
    have heq : next = population := hnext.symm.trans hreject
    simp [heq]
  · have hcard : (representedWeights next).card =
        (representedWeights population).card + 1 := by
      rw [← hnext]
      exact oneMinMaxPopulation_new_weight_card_step
        population child hseen
    have hbudget :
        oneMinMaxQuadraticBudget n population.card -
          oneMinMaxQuadraticBudget n next.card =
        (n : Real) * (population.card : Real) := by
      rw [← hnext]
      simpa only [if_neg hseen] using
        (oneMinMaxQuadraticBudget_select_decrease population child)
    simp only [if_pos hcard, hbudget]

/-- The stochastic quadratic budget drops by at least one in expectation
on every nonempty, incomplete OneMinMax population. The true selection
probability retains its cardinality denominator until the last step. -/
theorem oneMinMaxQuadraticBudget_drift_ge_one {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    1 ≤ ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        oneMinMaxQuadraticBudget n next.card) population := by
  have hprob := oneMinMax_expansion_ge_current_population_card
    population hpop hmissing
  have hcardpos : 0 < population.card := Finset.card_pos.mpr hpop
  have hcard : (0 : Real) < (population.card : Real) := by
    exact_mod_cast hcardpos
  have hnreal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hdenom : (0 : Real) <
      (population.card : Real) * (n : Real) := by positivity
  have hfactor : (0 : Real) ≤
      (n : Real) * (population.card : Real) := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hprob hfactor
  have hcancel :
      (1 / ((population.card : Real) * (n : Real))) *
        ((n : Real) * (population.card : Real)) = 1 := by
    have hne : (population.card : Real) * (n : Real) ≠ 0 :=
      ne_of_gt hdenom
    rw [mul_comm (n : Real) (population.card : Real), one_div]
    exact inv_mul_cancel₀ hne
  calc
    (1 : Real) =
        (1 / ((population.card : Real) * (n : Real))) *
          ((n : Real) * (population.card : Real)) := hcancel.symm
    _ ≤ oneMinMaxExpansionMass population *
          ((n : Real) * (population.card : Real)) := hscaled
    _ = ECRuntime.driftAt (semoTotalTransition oneMinMax)
        (fun next : Finset (ECRuntime.BitString n) =>
          oneMinMaxQuadraticBudget n next.card) population :=
      (oneMinMaxQuadraticBudget_drift_eq_expansion
        population hpop hn).symm

end ECRuntimeMOCO
