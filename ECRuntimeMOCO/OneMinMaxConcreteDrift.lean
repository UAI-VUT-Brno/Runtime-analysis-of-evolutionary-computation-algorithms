import ECRuntimeMOCO.OneMinMaxStochasticMatrix

/-!
# M3 / Covantes Osuna et al. (2020), Stage 548: genuine SEMO drift

This module closes the gap between the earlier lower bound for the mass of
all weight-expanding SEMO transitions and the finite stochastic matrix's
one-step expected decrease in the missing-front potential. No independence
of choices between generations is assumed. The established lower bound is
coarse (order 1/n²), rather than the paper's tight harmonic estimate.
The remaining runtime step must account for the reachable valid-state
invariant when applying the generic whole-state additive-drift theorem.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every nonzero entry of the *actual* SEMO transition weight has a
concrete parent and mutation coordinate that produce that next archive. -/
theorem semoTransitionWeight_has_choice {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population next : Finset (ECRuntime.BitString n))
    (hweight : semoTransitionWeight fitness population next ≠ 0) :
    ∃ parent ∈ population, ∃ index : Fin n,
      semoSelect fitness population (oneBitOffspring parent index) = next := by
  classical
  by_contra hnone
  have hnone' : ∀ parent ∈ population, ∀ index : Fin n,
      semoSelect fitness population (oneBitOffspring parent index) ≠ next := by
    intro parent hp index heq
    exact hnone ⟨parent, hp, index, heq⟩
  apply hweight
  unfold semoTransitionWeight
  apply Finset.sum_eq_zero
  intro parent hp
  apply Finset.sum_eq_zero
  intro index _
  simp [hnone' parent hp index]

/-- Potential in real numbers, suitable for the library's finite-state
expectation and drift definitions. -/
noncomputable def oneMinMaxMissingReal {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  (oneMinMaxMissingCount population : Real)

/-- All positive-mass successors of the actual SEMO kernel have a potential
no larger than that of their parent population. -/
theorem oneMinMaxMissingReal_mono_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hweight : semoTransitionWeight oneMinMax population next ≠ 0) :
    oneMinMaxMissingReal next ≤ oneMinMaxMissingReal population := by
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hweight
  change (oneMinMaxMissingCount next : Real) ≤
    (oneMinMaxMissingCount population : Real)
  rw [← hnext]
  exact_mod_cast oneMinMaxMissingCount_select_le
    population (oneBitOffspring parent index)

/-- Every successor that increases the number of represented weights by
exactly one decreases the missing-weight potential by exactly one. -/
theorem oneMinMaxMissingReal_drop_one {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hcard : (representedWeights next).card =
      (representedWeights population).card + 1) :
    oneMinMaxMissingReal population - oneMinMaxMissingReal next = 1 := by
  have hcur := representedWeights_card_le population
  have hnext := representedWeights_card_le next
  have hdrop : oneMinMaxMissingCount next + 1 =
      oneMinMaxMissingCount population := by
    unfold oneMinMaxMissingCount
    omega
  have hcast : ((oneMinMaxMissingCount next : Nat) : Real) + 1 =
      (oneMinMaxMissingCount population : Real) := by
    exact_mod_cast hdrop
  unfold oneMinMaxMissingReal
  linarith

/-- Stochasticity expresses the drift of any real observable as the
nonnegative-transition-weighted sum of all one-step decreases. -/
theorem driftAt_eq_sum_weighted_decrease
    {State : Type*} [Fintype State]
    (matrix : ECRuntime.TransitionMatrix State)
    (hmarkov : ECRuntime.IsStochastic matrix)
    (V : State → Real) (state : State) :
    ECRuntime.driftAt matrix V state =
      ∑ next : State, matrix state next * (V state - V next) := by
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  calc
    V state - ∑ next, matrix state next * V next =
      (∑ next, matrix state next) * V state -
        ∑ next, matrix state next * V next := by
          rw [hmarkov.2 state, one_mul]
    _ = ∑ next, matrix state next * (V state - V next) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro next _
      ring

/-- The actual one-step drift of OneMinMax's missing-front potential is at
least the entire probability mass of archive-expanding SEMO outcomes. -/
theorem oneMinMaxMissingReal_drift_ge_expansion {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hnonempty : population.Nonempty) (hn : 0 < n) :
    oneMinMaxExpansionMass population ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxMissingReal population := by
  classical
  have hpoint (next : Finset (ECRuntime.BitString n)) :
      (if (representedWeights next).card =
          (representedWeights population).card + 1 then
          semoTransitionWeight oneMinMax population next else 0) ≤
        semoTransitionWeight oneMinMax population next *
          (oneMinMaxMissingReal population - oneMinMaxMissingReal next) := by
    by_cases hzero : semoTransitionWeight oneMinMax population next = 0
    · simp [hzero]
    · have hmono := oneMinMaxMissingReal_mono_of_positive_weight
        population next hzero
      by_cases hnew : (representedWeights next).card =
          (representedWeights population).card + 1
      · have hdrop := oneMinMaxMissingReal_drop_one population next hnew
        simp [hnew, hdrop]
      · simp only [if_neg hnew]
        exact mul_nonneg
          (semoTransitionWeight_nonneg oneMinMax population next)
          (sub_nonneg.mpr hmono)
  have hsum : ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population =
      ∑ next : Finset (ECRuntime.BitString n),
        semoTransitionWeight oneMinMax population next *
          (oneMinMaxMissingReal population - oneMinMaxMissingReal next) := by
    rw [driftAt_eq_sum_weighted_decrease
      (semoTotalTransition oneMinMax)
      (semoTotalTransition_stochastic oneMinMax)
      oneMinMaxMissingReal population]
    apply Finset.sum_congr rfl
    intro next _
    rw [semoTotalTransition_valid_row oneMinMax population next hnonempty hn]
  calc
    oneMinMaxExpansionMass population =
        ∑ next : Finset (ECRuntime.BitString n),
          (if (representedWeights next).card =
              (representedWeights population).card + 1 then
              semoTransitionWeight oneMinMax population next else 0) := rfl
    _ ≤ ∑ next : Finset (ECRuntime.BitString n),
          semoTransitionWeight oneMinMax population next *
            (oneMinMaxMissingReal population - oneMinMaxMissingReal next) :=
      Finset.sum_le_sum (fun next _ => hpoint next)
    _ = ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxMissingReal population := hsum.symm

/-- Thus *every* nonempty, incomplete, weight-unique OneMinMax archive has
strictly positive expected potential decrease, with a dimension-only floor.
This is the missing drift inequality for a first coarse polynomial bound. -/
theorem oneMinMaxMissingReal_drift_ge_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hnonempty : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxMissingReal population := by
  exact le_trans
    (oneMinMax_expansion_ge_uniform_of_incomplete
      population hnonempty hunique hmissing)
    (oneMinMaxMissingReal_drift_ge_expansion population hnonempty hn)

end ECRuntimeMOCO
