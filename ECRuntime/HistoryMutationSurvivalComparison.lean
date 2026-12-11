import ECRuntime.HistorySelectedMutationCDF
import ECRuntime.LevelExitTail
import Mathlib

open scoped BigOperators
namespace ECRuntime

/-! P10: actual finite-horizon comparison for history-selected mutation.
The comparator uses source minimization and zero-count optimum. Uniform
initialization, arbitrary-optimum transport and trajectory identification are
separate obligations; no order invariant is assumed at the public boundary. -/

/-- Finite layer-cake identity at a bounded natural count. -/
private theorem finiteCount_layercake_point (V : ℕ → ℝ) :
    ∀ N k, k ≤ N → V k = V N - ∑ j ∈ Finset.range N,
      if k ≤ j then V (j + 1) - V j else 0 := by
  intro N
  induction N with
  | zero =>
      intro k hk
      have : k = 0 := by omega
      subst k
      simp
  | succ N ih =>
      intro k hk
      by_cases hkN : k ≤ N
      · rw [Finset.sum_range_succ, if_pos hkN]
        have h := ih k hkN
        linarith
      · have heq : k = N + 1 := by omega
        subst k
        have hz : (∑ j ∈ Finset.range (N + 1),
            if N + 1 ≤ j then V (j + 1) - V j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' := Finset.mem_range.mp hj
          simp [show ¬ N + 1 ≤ j by omega]
        rw [hz, sub_zero]

/-- Finite count expectation expressed by its lower CDF. -/
private theorem finiteCount_layercake {α : Type*} [Fintype α]
    (w : α → ℝ) (f : α → ℕ) (V : ℕ → ℝ) (N : ℕ)
    (hw : ∑ x, w x = 1) (hf : ∀ x, f x ≤ N) :
    (∑ x, w x * V (f x)) = V N - ∑ j ∈ Finset.range N,
      (V (j + 1) - V j) * finiteEventMass w (fun x => f x ≤ j) := by
  classical
  calc
    (∑ x, w x * V (f x)) = ∑ x, w x *
        (V N - ∑ j ∈ Finset.range N, if f x ≤ j then V (j + 1) - V j else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← finiteCount_layercake_point V N (f x) (hf x)]
    _ = (∑ x, w x) * V N - ∑ x, ∑ j ∈ Finset.range N,
        w x * (if f x ≤ j then V (j + 1) - V j else 0) := by
      simp_rw [mul_sub, Finset.mul_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = V N - ∑ j ∈ Finset.range N,
        (V (j + 1) - V j) * finiteEventMass w (fun x => f x ≤ j) := by
      rw [hw, one_mul, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : f x ≤ j <;> simp [hx, mul_comm]

/-- CDF order implies expectation order for nondecreasing bounded-count tests. -/
theorem finiteCount_expectation_mono_of_cdf
    {α β : Type*} [Fintype α] [Fintype β]
    (wa : α → ℝ) (wb : β → ℝ) (fa : α → ℕ) (fb : β → ℕ)
    (N : ℕ) (ha : ∑ x, wa x = 1) (hb : ∑ y, wb y = 1)
    (hfa : ∀ x, fa x ≤ N) (hfb : ∀ y, fb y ≤ N)
    (hCDF : ∀ j, finiteEventMass wb (fun y => fb y ≤ j) ≤
      finiteEventMass wa (fun x => fa x ≤ j))
    (V : ℕ → ℝ) (hV : Monotone V) :
    (∑ x, wa x * V (fa x)) ≤ ∑ y, wb y * V (fb y) := by
  rw [finiteCount_layercake wa fa V N ha hfa,
    finiteCount_layercake wb fb V N hb hfb]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hCDF j) (sub_nonneg.mpr (hV (Nat.le_succ j)))

/-- A finite monotone envelope represents any nonnegative count-monotone test. -/
private noncomputable def countEnvelope {n : ℕ} (F : BitString n → ℝ) (d : ℕ) : ℝ :=
  (Finset.univ : Finset (BitString n)).sup' Finset.univ_nonempty
    (fun x => if oneCount x ≤ d then F x else 0)

/-- The count envelope is monotone, including beyond the dimension. -/
private theorem countEnvelope_mono {n : ℕ} (F : BitString n → ℝ)
    (hF : ∀ x, 0 ≤ F x) : Monotone (countEnvelope F) := by
  classical
  intro a b hab
  apply Finset.sup'_mono_fun
  intro x _
  by_cases hxa : oneCount x ≤ a
  · simp [hxa, hxa.trans hab]
  · by_cases hxb : oneCount x ≤ b <;> simp [hxa, hxb, hF x]

/-- At a realized count the envelope equals the original test exactly. -/
private theorem countEnvelope_at_count {n : ℕ} (F : BitString n → ℝ)
    (hF : ∀ x, 0 ≤ F x)
    (hmono : ∀ a b, oneCount a ≤ oneCount b → F a ≤ F b)
    (x : BitString n) : countEnvelope F (oneCount x) = F x := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro y _
    by_cases hy : oneCount y ≤ oneCount x
    · simpa [hy] using hmono y x hy
    · simpa [hy] using hF x
  · have h := Finset.le_sup'
      (fun y : BitString n => if oneCount y ≤ oneCount x then F y else 0)
      (Finset.mem_univ x)
    simpa [countEnvelope] using h

/-- Actual elitist independent-bit OneMax survival in source minimization
convention. Horizon counts additional mutations before hitting zero count. -/
noncomputable def minOneMaxSurvival {n : ℕ} (p : ℝ) (t : ℕ) (x : BitString n) : ℝ :=
  finiteLevelSurvival
    (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
    {z | 0 < oneCount z} t x

/-- Elitist minimum-OneMax selection has exactly the minimum offspring count. -/
theorem minOneMax_selected_count {n : ℕ}
    (x : BitString n) (M : MutationMask n) :
    oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) =
      min (oneCount x) (oneCount (mutateWithMask x M)) := by
  classical
  simp only [selectedAfterMask, elitistSelect, neg_le_neg_iff, Nat.cast_le]
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (by omega)).symm

/-- Actual comparator survival is nonnegative at every horizon. -/
private theorem minOneMaxSurvival_nonneg {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) (x : BitString n) :
    0 ≤ minOneMaxSurvival p t x := by
  exact finiteLevelSurvival_nonneg _ _ (onePlusOneTransition_stochastic hp0 hp1 _) t x

/-- A comparator already at zero count has no avoidance mass. -/
private theorem minOneMaxSurvival_of_zero {n : ℕ}
    (p : ℝ) (t : ℕ) (x : BitString n) (hx : oneCount x = 0) :
    minOneMaxSurvival p t x = 0 := by
  exact finiteLevelSurvival_eq_zero_of_not_mem _ _ t x (by simp [hx])

/-- The actual selected-state recursion agrees with raw-mask expectation. -/
theorem minOneMaxSurvival_succ_mask {n : ℕ}
    (p : ℝ) (t : ℕ) (x : BitString n) (hx : 0 < oneCount x) :
    minOneMaxSurvival p (t + 1) x = ∑ M : MutationMask n, mutationMaskWeight p M *
      minOneMaxSurvival p t
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) := by
  classical
  unfold minOneMaxSurvival
  rw [finiteLevelSurvival_succ_of_mem _ _ t x hx]
  exact pushforwardWeight_expectation _ _ _

/-- Actual finite-horizon elitist OneMax survival is nondecreasing in initial
one-count for every independent mutation rate at most one half. -/
theorem minOneMaxSurvival_count_mono {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (t : ℕ)
    (a b : BitString n) (hab : oneCount a ≤ oneCount b) :
    minOneMaxSurvival p t a ≤ minOneMaxSurvival p t b := by
  classical
  have hp1 : p ≤ 1 := by linarith
  induction t generalizing a b with
  | zero =>
      by_cases ha : 0 < oneCount a
      · have hb : 0 < oneCount b := lt_of_lt_of_le ha hab
        simp [minOneMaxSurvival, finiteLevelSurvival, ha, hb]
      · simp only [minOneMaxSurvival, finiteLevelSurvival, Set.mem_setOf_eq, if_neg ha]
        split_ifs <;> norm_num
  | succ t ih =>
      by_cases ha : oneCount a = 0
      · rw [minOneMaxSurvival_of_zero p (t + 1) a ha]
        exact minOneMaxSurvival_nonneg hp0 hp1 _ _
      have hapos : 0 < oneCount a := Nat.pos_of_ne_zero ha
      have hbpos : 0 < oneCount b := lt_of_lt_of_le hapos hab
      let F : BitString n → ℝ := minOneMaxSurvival p t
      let V : ℕ → ℝ := countEnvelope F
      have hF : ∀ x, 0 ≤ F x := minOneMaxSurvival_nonneg hp0 hp1 t
      have hV : Monotone V := countEnvelope_mono F hF
      have hrepr (x : BitString n) : F x = V (oneCount x) :=
        (countEnvelope_at_count F hF (fun x y hxy => ih x y hxy) x).symm
      have hrec (x : BitString n) (hx : 0 < oneCount x) :
          minOneMaxSurvival p (t + 1) x = ∑ M : MutationMask n, mutationMaskWeight p M *
            V (min (oneCount x) (oneCount (mutateWithMask x M))) := by
        rw [minOneMaxSurvival_succ_mask p t x hx]
        apply Finset.sum_congr rfl
        intro M _
        congr 1
        change F _ = _
        rw [hrepr, minOneMax_selected_count]
      rw [hrec a hapos, hrec b hbpos]
      calc
        (∑ M : MutationMask n, mutationMaskWeight p M *
            V (min (oneCount a) (oneCount (mutateWithMask a M)))) ≤
            ∑ M : MutationMask n, mutationMaskWeight p M *
              V (min (oneCount a) (oneCount (mutateWithMask b M))) := by
          exact finiteCount_expectation_mono_of_cdf
            (mutationMaskWeight p) (mutationMaskWeight p)
            (fun M : MutationMask n => oneCount (mutateWithMask a M))
            (fun M : MutationMask n => oneCount (mutateWithMask b M)) n
            (mutationMaskWeight_sum n p) (mutationMaskWeight_sum n p)
            (fun M => oneCount_le _) (fun M => oneCount_le _)
            (fun j => independentBitMutation_oneCount_cdf_antitone hp0 hpHalf a b hab j)
            (fun d => V (min (oneCount a) d)) (fun i j hij => hV (min_le_min le_rfl hij))
        _ ≤ ∑ M : MutationMask n, mutationMaskWeight p M *
              V (min (oneCount b) (oneCount (mutateWithMask b M))) := by
          apply Finset.sum_le_sum
          intro M _
          exact mul_le_mul_of_nonneg_left (hV (min_le_min hab le_rfl))
            (mutationMaskWeight_nonneg hp0 hp1 M)

/-- Actual avoidance mass after further queries of a full-history policy.
Every queried point is retained in order, including rejected offspring;
zero count anywhere in history makes subsequent avoidance zero. -/
noncomputable def historyMutationAvoidance {n : ℕ}
    (π : MutationHistoryParentPolicy n) (p : ℝ) :
    (t : ℕ) → {m : ℕ} → (Fin (m + 1) → BitString n) → ℝ
  | 0, _, h => if 0 < oneCount (h (historyMinimumCountIndex h)) then 1 else 0
  | t + 1, _, h => if 0 < oneCount (h (historyMinimumCountIndex h)) then
      ∑ y : BitString n, historyMutationOffspringWeight π p h y *
        historyMutationAvoidance π p t (Fin.snoc h y) else 0

/-- Appending a query updates the actual historical minimum by `min`. -/
theorem historyMinimumCount_snoc {n m : ℕ}
    (h : Fin (m + 1) → BitString n) (y : BitString n) :
    oneCount ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n)
      (historyMinimumCountIndex (Fin.snoc h y))) =
      min (oneCount (h (historyMinimumCountIndex h))) (oneCount y) := by
  classical
  apply le_antisymm
  · apply le_min
    · have hh := historyMinimumCountIndex_minimal (Fin.snoc h y)
        (historyMinimumCountIndex h).castSucc
      simpa only [Fin.snoc_castSucc] using hh
    · have hh := historyMinimumCountIndex_minimal (Fin.snoc h y) (Fin.last (m + 1))
      simpa only [Fin.snoc_last] using hh
  · have hlower (i : Fin ((m + 1) + 1)) :
        min (oneCount (h (historyMinimumCountIndex h))) (oneCount y) ≤
          oneCount ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n) i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using
          (min_le_right (oneCount (h (historyMinimumCountIndex h))) (oneCount y))
      · simpa only [Fin.snoc_castSucc] using
          (min_le_left (oneCount (h (historyMinimumCountIndex h))) (oneCount y)).trans
            (historyMinimumCountIndex_minimal h j)
    exact hlower _

/-- For every finite ordered history and history-dependent parent policy,
actual elitist OneMax started at the constructed best historical point has
no larger finite-horizon avoidance probability. No order invariant is assumed. -/
theorem minOneMaxSurvival_le_historyMutationAvoidance
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (π : MutationHistoryParentPolicy n) (t : ℕ) {m : ℕ}
    (h : Fin (m + 1) → BitString n) :
    minOneMaxSurvival p t (h (historyMinimumCountIndex h)) ≤
      historyMutationAvoidance π p t h := by
  classical
  have hp1 : p ≤ 1 := by linarith
  induction t generalizing m with
  | zero => simp [minOneMaxSurvival, finiteLevelSurvival, historyMutationAvoidance]
  | succ t ih =>
      let b : BitString n := h (historyMinimumCountIndex h)
      by_cases hb : oneCount b = 0
      · rw [minOneMaxSurvival_of_zero p (t + 1) _ hb]
        have hn : ¬ 0 < oneCount (h (historyMinimumCountIndex h)) := by
          change ¬ 0 < oneCount b
          omega
        simp [historyMutationAvoidance, hn]
      have hbpos : 0 < oneCount b := Nat.pos_of_ne_zero hb
      let F : BitString n → ℝ := minOneMaxSurvival p t
      let V : ℕ → ℝ := countEnvelope F
      have hF : ∀ x, 0 ≤ F x := minOneMaxSurvival_nonneg hp0 hp1 t
      have hV : Monotone V := countEnvelope_mono F hF
      have hrepr (x : BitString n) : F x = V (oneCount x) :=
        (countEnvelope_at_count F hF
          (fun x y hxy => minOneMaxSurvival_count_mono hp0 hpHalf t x y hxy) x).symm
      have hrow := historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 h
      have hrec : minOneMaxSurvival p (t + 1) b =
          ∑ M : MutationMask n, mutationMaskWeight p M *
            V (min (oneCount b) (oneCount (mutateWithMask b M))) := by
        rw [minOneMaxSurvival_succ_mask p t b hbpos]
        apply Finset.sum_congr rfl
        intro M _
        congr 1
        change F _ = _
        rw [hrepr, minOneMax_selected_count]
      change minOneMaxSurvival p (t + 1) b ≤ _
      rw [hrec]
      have havoid : historyMutationAvoidance π p (t + 1) h =
          ∑ y : BitString n, historyMutationOffspringWeight π p h y *
            historyMutationAvoidance π p t (Fin.snoc h y) := by
        rw [historyMutationAvoidance]
        exact if_pos hbpos
      rw [havoid]
      calc
        (∑ M : MutationMask n, mutationMaskWeight p M *
            V (min (oneCount b) (oneCount (mutateWithMask b M)))) ≤
            ∑ y : BitString n, historyMutationOffspringWeight π p h y *
              V (min (oneCount b) (oneCount y)) := by
          exact finiteCount_expectation_mono_of_cdf
            (mutationMaskWeight p) (historyMutationOffspringWeight π p h)
            (fun M : MutationMask n => oneCount (mutateWithMask b M))
            oneCount n (mutationMaskWeight_sum n p) hrow.2
            (fun M => oneCount_le _) oneCount_le
            (fun j => historySelectedMutation_oneCount_cdf_le_minimum π hp0 hpHalf h j)
            (fun d => V (min (oneCount b) d)) (fun i j hij => hV (min_le_min le_rfl hij))
        _ ≤ ∑ y : BitString n, historyMutationOffspringWeight π p h y *
              historyMutationAvoidance π p t (Fin.snoc h y) := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ (hrow.1 y)
          have heq : minOneMaxSurvival p t
              ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n)
                (historyMinimumCountIndex (Fin.snoc h y))) =
                V (min (oneCount b) (oneCount y)) := by
            change F _ = _
            rw [hrepr, historyMinimumCount_snoc]
          rw [← heq]
          exact ih (Fin.snoc h y)

end ECRuntime
