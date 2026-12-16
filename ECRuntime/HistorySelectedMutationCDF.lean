import ECRuntime.IndependentBitCountStochasticOrder
import Mathlib

open scoped BigOperators
namespace ECRuntime

/-! P10: actual one-step semantics for arbitrary history-based parent selection.
Policies may inspect the entire ordered query history, a superclass containing
the source fitness-history policies. Full-horizon survival and initialization
remain separate obligations. -/

/-- A probability law over parent indices for every nonempty ordered history.
The fields define admissible randomized selection mechanisms. -/
structure MutationHistoryParentPolicy (n : ℕ) where
  /-- Selection weight of a historical index, allowed to depend on full history. -/
  weight : {m : ℕ} → (Fin (m + 1) → BitString n) → Fin (m + 1) → ℝ
  /-- Parent-selection weights are nonnegative. -/
  nonneg : ∀ {m : ℕ} (h : Fin (m + 1) → BitString n) i, 0 ≤ weight h i
  /-- The total parent-selection mass is one. -/
  sum_eq_one : ∀ {m : ℕ} (h : Fin (m + 1) → BitString n), ∑ i, weight h i = 1

/-- Actual next-query row: sample a historical parent, then independently
mutate its bits. No selection of the offspring is performed. -/
noncomputable def historyMutationOffspringWeight {n m : ℕ}
    (π : MutationHistoryParentPolicy n) (p : ℝ)
    (h : Fin (m + 1) → BitString n) (y : BitString n) : ℝ :=
  ∑ i : Fin (m + 1), π.weight h i *
    pushforwardWeight (mutationMaskWeight p) (mutateWithMask (h i)) y

/-- The actual history-selected row is a probability distribution for every
history when the independent-bit rate is admissible. -/
theorem historyMutationOffspringWeight_isProbabilityRow
    {n m : ℕ} (π : MutationHistoryParentPolicy n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) :
    (∀ y : BitString n, 0 ≤ historyMutationOffspringWeight π p h y) ∧
      (∑ y : BitString n, historyMutationOffspringWeight π p h y) = 1 := by
  classical
  constructor
  · intro y
    unfold historyMutationOffspringWeight
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (π.nonneg h i)
      (pushforwardWeight_nonneg (mutationMaskWeight p) (mutateWithMask (h i))
        (fun M => mutationMaskWeight_nonneg hp0 hp1 M) y)
  · unfold historyMutationOffspringWeight
    rw [Finset.sum_comm]
    calc
      (∑ i : Fin (m + 1), ∑ y : BitString n, π.weight h i *
        pushforwardWeight (mutationMaskWeight p) (mutateWithMask (h i)) y) =
          ∑ i : Fin (m + 1), π.weight h i *
            (∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
              (mutateWithMask (h i)) y) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i : Fin (m + 1), π.weight h i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pushforwardWeight_sum, mutationMaskWeight_sum, mul_one]
      _ = 1 := π.sum_eq_one h

/-- An actual minimum-count index, constructed from the finite nonempty history. -/
noncomputable def historyMinimumCountIndex {n m : ℕ}
    (h : Fin (m + 1) → BitString n) : Fin (m + 1) :=
  Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset (Fin (m + 1))) (fun i => oneCount (h i))
    Finset.univ_nonempty)

/-- The constructed index is minimal, without a caller-supplied invariant. -/
theorem historyMinimumCountIndex_minimal {n m : ℕ}
    (h : Fin (m + 1) → BitString n) (i : Fin (m + 1)) :
    oneCount (h (historyMinimumCountIndex h)) ≤ oneCount (h i) := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset (Fin (m + 1))) (fun j => oneCount (h j))
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Actual offspring event mass equals the normalized mixture of the actual
parent-specific mask event masses, without a conditional-kernel premise. -/
private theorem historyMutationOffspring_eventMass {n m : ℕ}
    (π : MutationHistoryParentPolicy n) (p : ℝ)
    (h : Fin (m + 1) → BitString n) (event : BitString n → Prop) :
    finiteEventMass (historyMutationOffspringWeight π p h) event =
      ∑ i : Fin (m + 1), π.weight h i * finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => event (mutateWithMask (h i) M)) := by
  classical
  simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
  unfold historyMutationOffspringWeight
  calc
    (∑ y : BitString n, if event y then ∑ i : Fin (m + 1), π.weight h i *
      pushforwardWeight (mutationMaskWeight p) (mutateWithMask (h i)) y else 0) =
        ∑ y : BitString n, ∑ i : Fin (m + 1), π.weight h i *
          (if event y then pushforwardWeight (mutationMaskWeight p)
            (mutateWithMask (h i)) y else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : event y <;> simp [hy]
    _ = ∑ i : Fin (m + 1), ∑ y : BitString n, π.weight h i *
        (if event y then pushforwardWeight (mutationMaskWeight p)
          (mutateWithMask (h i)) y else 0) := Finset.sum_comm
    _ = ∑ i : Fin (m + 1), π.weight h i * (∑ y : BitString n, if event y then
        pushforwardWeight (mutationMaskWeight p) (mutateWithMask (h i)) y else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i : Fin (m + 1), π.weight h i * (∑ M : MutationMask n,
        if event (mutateWithMask (h i) M) then mutationMaskWeight p M else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simpa only [mul_ite, mul_one, mul_zero] using
        pushforwardWeight_expectation (mutationMaskWeight p) (mutateWithMask (h i))
          (fun y => if event y then (1 : ℝ) else 0)

/-- Arbitrary history-based parent selection has no larger lower offspring-count
CDF than mutation of the constructed minimum-count historical parent. All
minimum and selection facts follow from the history and the policy definition. -/
theorem historySelectedMutation_oneCount_cdf_le_minimum
    {n m : ℕ} {p : ℝ} (π : MutationHistoryParentPolicy n)
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (h : Fin (m + 1) → BitString n) (j : ℕ) :
    finiteEventMass (historyMutationOffspringWeight π p h)
      (fun y : BitString n => oneCount y ≤ j) ≤
    finiteEventMass (mutationMaskWeight p) (fun M : MutationMask n =>
      oneCount (mutateWithMask (h (historyMinimumCountIndex h)) M) ≤ j) := by
  classical
  let best := historyMinimumCountIndex h
  have hbest : ∀ i, oneCount (h best) ≤ oneCount (h i) := historyMinimumCountIndex_minimal h
  change finiteEventMass (historyMutationOffspringWeight π p h)
      (fun y : BitString n => oneCount y ≤ j) ≤
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask (h best) M) ≤ j)
  rw [historyMutationOffspring_eventMass]
  calc
    (∑ i : Fin (m + 1), π.weight h i * finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask (h i) M) ≤ j)) ≤
      ∑ i : Fin (m + 1), π.weight h i * finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask (h best) M) ≤ j) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (independentBitMutation_oneCount_cdf_antitone
        hp0 hpHalf (h best) (h i) (hbest i) j) (π.nonneg h i)
    _ = (∑ i : Fin (m + 1), π.weight h i) * finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask (h best) M) ≤ j) := by
      rw [Finset.sum_mul]
    _ = finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask (h best) M) ≤ j) := by
      rw [π.sum_eq_one h, one_mul]

end ECRuntime
