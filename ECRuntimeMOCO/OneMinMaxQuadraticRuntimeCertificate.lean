import ECRuntimeMOCO.OneMinMaxQuadraticExpectedDrift
import ECRuntimeMOCO.OneMinMaxTrueFrontRuntime
import ECRuntime.AdditiveDrift

/-!
# M3 / Stage 618: global quadratic-budget runtime certificate

The verified Stage 613 proves a full-stochastic one-step decrease of at
least one for the quadratic waiting-time budget, but only on valid states.
This module aims to close the remaining additive-drift bridge using a
zero-on-invalid guarded budget, the proven valid-state transition closure,
and ECRuntime's already certified finite-state additive-drift theorem.
The resulting polynomial expected runtime is for actual OneMinMax SEMO,
not the tighter harmonic bound claimed in the source paper.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The quadratic budget is used only on reachable valid populations;
invalid states are guarded by a zero potential. -/
noncomputable def oneMinMaxGuardedQuadraticBudget {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if oneMinMaxValid population then
    oneMinMaxQuadraticBudget n population.card else 0

/-- The original quadratic budget is nonnegative for any cardinality
at most `n+1`. This is an elementary factorization into nonnegative terms. -/
theorem oneMinMaxQuadraticBudget_nonneg_of_card_le
    (n c : Nat) (hc : c ≤ n + 1) :
    0 ≤ oneMinMaxQuadraticBudget n c := by
  have hcle : (c : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hc
  have hleft : (0 : Real) ≤ ((n + 1 : Nat) : Real) - (c : Real) := by
    linarith
  have hright : (0 : Real) ≤ (n : Real) + (c : Real) := by positivity
  have hprod := mul_nonneg hleft hright
  have hdiff : (0 : Real) ≤
      ((n + 1 : Nat) : Real) * (n : Real) -
        (c : Real) * ((c : Real) - 1) := by
    push_cast at hprod ⊢
    nlinarith
  unfold oneMinMaxQuadraticBudget
  exact mul_nonneg (div_nonneg (by positivity) (by norm_num)) hdiff

/-- The guarded quadratic budget is nonnegative at every finite state. -/
theorem oneMinMaxGuardedQuadraticBudget_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxGuardedQuadraticBudget population := by
  classical
  by_cases hv : oneMinMaxValid population
  · simp only [oneMinMaxGuardedQuadraticBudget, if_pos hv]
    exact oneMinMaxQuadraticBudget_nonneg_of_card_le n population.card
      (oneMinMaxWeightUnique_card_le population hv.2)
  · simp [oneMinMaxGuardedQuadraticBudget, hv]

/-- A complete valid OneMinMax front has precisely `n+1` representatives,
so its quadratic budget vanishes. Invalid states vanish by construction. -/
theorem oneMinMaxGuardedQuadraticBudget_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ oneMinMaxResolvedOrInvalid) :
    oneMinMaxGuardedQuadraticBudget population = 0 := by
  classical
  change ¬ oneMinMaxValid population ∨
    oneMinMaxMissingCount population = 0 at htarget
  rcases htarget with hbad | hzero
  · simp [oneMinMaxGuardedQuadraticBudget, hbad]
  · by_cases hv : oneMinMaxValid population
    · have hcardweights : (representedWeights population).card = n + 1 := by
        unfold oneMinMaxMissingCount at hzero
        have hbound := representedWeights_card_le population
        omega
      have hcard : population.card = n + 1 := by
        exact (oneMinMaxWeightUnique_card_eq population hv.2).trans hcardweights
      simp only [oneMinMaxGuardedQuadraticBudget, if_pos hv]
      rw [hcard]
      simp only [oneMinMaxQuadraticBudget, Nat.cast_add, Nat.cast_one]
      ring
    · simp [oneMinMaxGuardedQuadraticBudget, hv]

/-- On every reachable valid population, guarding does not change
quadratic-budget expected drift. Zero-mass invalid successors contribute
nothing to either expected value. -/
theorem oneMinMaxGuardedQuadraticBudget_drift_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hvalid : oneMinMaxValid population) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedQuadraticBudget population =
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        oneMinMaxQuadraticBudget n next.card) population := by
  classical
  obtain ⟨hpop, hunique⟩ := hvalid
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show oneMinMaxGuardedQuadraticBudget population =
    oneMinMaxQuadraticBudget n population.card from
      (by simp [oneMinMaxGuardedQuadraticBudget, hpop, hunique,
        oneMinMaxValid])]
  apply congrArg (fun z : Real => oneMinMaxQuadraticBudget n population.card - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hweight : semoTotalTransition oneMinMax population next = 0
  · simp [hweight]
  · have hnext := oneMinMax_valid_successor_of_positive_weight
      population next hn hpop hunique hweight
    rw [show oneMinMaxGuardedQuadraticBudget next =
      oneMinMaxQuadraticBudget n next.card from
        (by simp [oneMinMaxGuardedQuadraticBudget, oneMinMaxValid, hnext])]

/-- The actual stochastic kernel decreases the guarded quadratic budget
by at least one outside the enlarged resolved-or-invalid target. -/
theorem oneMinMaxGuardedQuadraticBudget_drift_ge_one {n : Nat}
    (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ oneMinMaxResolvedOrInvalid) :
    1 ≤ ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedQuadraticBudget population := by
  classical
  have hvalid : oneMinMaxValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population := by
    by_contra hnone
    push Not at hnone
    have hzero := (oneMinMaxMissingCount_eq_zero_iff population).2 hnone
    exact houtside (Or.inr hzero)
  rw [oneMinMaxGuardedQuadraticBudget_drift_eq_of_valid population hn hvalid]
  exact oneMinMaxQuadraticBudget_drift_ge_one population hn hvalid.1 hmissing

/-- Finite-state additive drift now bounds the hitting time of complete
fronts *or formally unreachable invalid states* by the quadratic budget. -/
theorem oneMinMaxSEMO_runtimeSup_resolvedOrInvalid_le_quadratic {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxResolvedOrInvalid start ≤
    ENNReal.ofReal (oneMinMaxGuardedQuadraticBudget start) := by
  classical
  have hbound := ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition oneMinMax) oneMinMaxResolvedOrInvalid
    oneMinMaxGuardedQuadraticBudget (1 : Real)
    (semoTotalTransition_stochastic oneMinMax)
    (by norm_num : (0 : Real) < 1)
    oneMinMaxGuardedQuadraticBudget_nonneg
    oneMinMaxGuardedQuadraticBudget_zero_on_target
    (oneMinMaxGuardedQuadraticBudget_drift_ge_one hn) start
  simpa [ECRuntime.additiveDriftRuntime] using hbound

/-- Actual OneMinMax SEMO expected full-front time has a state-dependent
quadratic certificate (a further step toward, but not, a harmonic bound). -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le_quadratic {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
    ENNReal.ofReal (oneMinMaxQuadraticBudget n start.card) := by
  classical
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q}) :
      (p ∈ oneMinMaxCompleteTarget ↔ p ∈ oneMinMaxResolvedOrInvalid) := by
    change oneMinMaxValid p at hp
    change (oneMinMaxMissingCount p = 0) ↔
      (¬ oneMinMaxValid p ∨ oneMinMaxMissingCount p = 0)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | oneMinMaxValid r}) :
      semoTotalTransition oneMinMax p q = 0 := by
    change oneMinMaxValid p at hp
    change ¬ oneMinMaxValid q at hq
    exact oneMinMax_invalid_successor_mass_zero p q hn hp.1 hp.2 hq
  have heq := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition oneMinMax)
    {p : Finset (ECRuntime.BitString n) | oneMinMaxValid p}
    oneMinMaxCompleteTarget oneMinMaxResolvedOrInvalid
    hagrees hclosed start hstart
  calc
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget start =
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxResolvedOrInvalid start := heq
    _ ≤ ENNReal.ofReal (oneMinMaxGuardedQuadraticBudget start) :=
      oneMinMaxSEMO_runtimeSup_resolvedOrInvalid_le_quadratic hn start
    _ = ENNReal.ofReal (oneMinMaxQuadraticBudget n start.card) := by
      simp [oneMinMaxGuardedQuadraticBudget, hstart]

end ECRuntimeMOCO
