import ECRuntime.HistoryMutationTrajectory

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Preorder
namespace ECRuntime

/-! P10: actual minimum-history-parent selection and shared iid uniform
initialization. Avoidance is compared at every query index, including during
initialization; no deterministic shift discards an earlier optimum. -/

/-- Always mutate a minimum-count previously queried point. The chosen index
is constructed from the entire history; ties do not add a premise. -/
noncomputable def minimumCountHistoryPolicy (n : ℕ) : MutationHistoryParentPolicy n where
  weight := fun h i => if i = historyMinimumCountIndex h then 1 else 0
  nonneg := by intro m h i; split <;> norm_num
  sum_eq_one := by intro m h; simp

/-- The comparator's next query is actual independent mutation of its selected parent. -/
private theorem minimumCountHistoryPolicy_row {n m : ℕ} (p : ℝ)
    (h : Fin (m + 1) → BitString n) (y : BitString n) :
    historyMutationOffspringWeight (minimumCountHistoryPolicy n) p h y =
      pushforwardWeight (mutationMaskWeight p)
        (mutateWithMask (h (historyMinimumCountIndex h))) y := by
  classical
  simp [historyMutationOffspringWeight, minimumCountHistoryPolicy, ite_mul]

/-- The actual best-history-parent query policy has exactly the finite avoidance
of elitist OneMax from the best supplied initial query. -/
theorem historyMutationAvoidance_minimumCountPolicy {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    ∀ t {m} (h : Fin (m + 1) → BitString n),
      historyMutationAvoidance (minimumCountHistoryPolicy n) p t h =
        minOneMaxSurvival p t (h (historyMinimumCountIndex h)) := by
  intro t
  induction t with
  | zero => intro m h; rfl
  | succ t ih =>
    intro m h
    by_cases hg : 0 < oneCount (h (historyMinimumCountIndex h))
    · rw [historyMutationAvoidance, if_pos hg, minOneMaxSurvival_succ_mask p t _ hg]
      simp_rw [ih, minimumCountHistoryPolicy_row]
      rw [pushforwardWeight_expectation]
      apply Finset.sum_congr rfl
      intro M _
      apply congrArg (fun r : ℝ => mutationMaskWeight p M * r)
      have hc : oneCount
          ((Fin.snoc h (mutateWithMask (h (historyMinimumCountIndex h)) M) :
              Fin ((m + 1) + 1) → BitString n)
            (historyMinimumCountIndex (Fin.snoc h
              (mutateWithMask (h (historyMinimumCountIndex h)) M)))) =
          oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ))
            (h (historyMinimumCountIndex h)) M) := by
        rw [historyMinimumCount_snoc, minOneMax_selected_count]
      exact le_antisymm
        (minOneMaxSurvival_count_mono hp0 hpHalf t _ _ hc.le)
        (minOneMaxSurvival_count_mono hp0 hpHalf t _ _ hc.ge)
    · rw [historyMutationAvoidance, if_neg hg]
      exact (finiteLevelSurvival_eq_zero_of_not_mem _ _ (t + 1)
        (h (historyMinimumCountIndex h)) hg).symm

/-- The actual infinite query law with `m+1` iid uniform initial queries.
Uniform measure on the finite tuple space is the product uniform distribution. -/
noncomputable def uniformHistoryMutationTrajectoryMeasure {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) : Measure (ℕ → BitString n) :=
  ((Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹) •
    ∑ h : Fin (m + 1) → BitString n, historyMutationTrajectoryMeasure π hp0 hp1 h

/-- Averaging the genuine conditional laws gives total probability one. -/
instance uniformHistoryMutationTrajectoryMeasure_isProbability {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    IsProbabilityMeasure (uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m) := by
  classical
  constructor
  simp [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- Before the supplied prefix ends, its projected law is independent of the
future parent policy, so initialization-time optima cannot be lost. -/
private theorem historyMutationTrajectory_prefix_independent {n m N : ℕ}
    (π ρ : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) (hN : N ≤ m) :
    historyMutationTrajectoryMeasure π hp0 hp1 h (historyMutationAvoidanceEvent n N) =
      historyMutationTrajectoryMeasure ρ hp0 hp1 h (historyMutationAvoidanceEvent n N) := by
  have hmap : (historyMutationTrajectoryMeasure π hp0 hp1 h).map (frestrictLe N) =
      (historyMutationTrajectoryMeasure ρ hp0 hp1 h).map (frestrictLe N) := by
    simp only [historyMutationTrajectoryMeasure, Kernel.traj_map_frestrictLe_apply,
      Kernel.partialTraj_le hN]
  have hpre (s : Set ((i : Finset.Iic N) → BitString n)) :
      historyMutationTrajectoryMeasure π hp0 hp1 h (frestrictLe N ⁻¹' s) =
        historyMutationTrajectoryMeasure ρ hp0 hp1 h (frestrictLe N ⁻¹' s) := by
    have hs : MeasurableSet s := s.to_countable.measurableSet
    simpa only [Measure.map_apply
      (measurable_frestrictLe (X := fun _ : ℕ => BitString n) N) hs] using
      congrArg (fun μ : Measure ((i : Finset.Iic N) → BitString n) => μ s) hmap
  exact hpre _

/-- With the same iid uniform initialization, every history mutation policy
avoids zero at least as long as actual minimum-OneMax parent selection.
The assertion includes every query horizon, even inside initialization. -/
theorem uniformHistoryMutationTrajectory_avoidance_comparison {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hp1 : p ≤ 1) (m N : ℕ) :
    uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m
        (historyMutationAvoidanceEvent n N) ≤
      uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
        (historyMutationAvoidanceEvent n N) := by
  classical
  simp only [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro h _
  by_cases hN : N ≤ m
  · exact le_of_eq (historyMutationTrajectory_prefix_independent
      (minimumCountHistoryPolicy n) π hp0 hp1 h hN)
  · have hm : m ≤ N := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [historyMutationTrajectoryMeasure_avoidance,
      historyMutationTrajectoryMeasure_avoidance,
      historyMutationAvoidance_minimumCountPolicy hp0 hpHalf]
    exact ENNReal.ofReal_le_ofReal
      (minOneMaxSurvival_le_historyMutationAvoidance hp0 hpHalf π t h)

end ECRuntime
