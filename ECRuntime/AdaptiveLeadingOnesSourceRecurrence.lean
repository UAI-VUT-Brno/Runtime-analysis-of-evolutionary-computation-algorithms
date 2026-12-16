import ECRuntime.AdaptiveLeadingOnesScoreFiberRuntime

open scoped BigOperators ENNReal
namespace ECRuntime

private noncomputable def distanceFormula (n : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else (q (n - i))⁻¹ +
    (1 / 2 : ℝ) * ∑ r : Fin n, if n - i < r.val then (q r.val)⁻¹ else 0

private theorem distanceFormula_succ (n : ℕ) (q : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    distanceFormula n q (k + 1) = (q (n - (k + 1)))⁻¹ + distanceFormula n q k -
      (if k = 0 then 0 else (q (n - k))⁻¹) / 2 := by
  classical
  by_cases hk0 : k = 0
  · subst k
    have hz : (∑ r : Fin n, if n - 1 < r.val then (q r.val)⁻¹ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hr : ¬ n - 1 < r.val := by have h := r.isLt; omega
      simp [hr]
    simp [distanceFormula, hz]
  · have hkn : n - k < n := by omega
    let b : Fin n := ⟨n - k, hkn⟩
    have hsplit (r : Fin n) :
        (if n - (k + 1) < r.val then (q r.val)⁻¹ else 0) =
          (if r = b then (q (n - k))⁻¹ else 0) +
            (if n - k < r.val then (q r.val)⁻¹ else 0) := by
      by_cases hr : r = b
      · subst r
        have hgap : n - (k + 1) < n - k := by omega
        simp [b, hgap]
      · have hne : r.val ≠ n - k := fun hv => hr (Fin.ext hv)
        by_cases hlt : n - k < r.val
        · have hlt' : n - (k + 1) < r.val := by omega
          simp [hr, hlt, hlt']
        · have hlt' : ¬ n - (k + 1) < r.val := by omega
          simp [hr, hlt, hlt']
    have htail : (∑ r : Fin n, if n - (k + 1) < r.val then (q r.val)⁻¹ else 0) =
        (q (n - k))⁻¹ + ∑ r : Fin n, if n - k < r.val then (q r.val)⁻¹ else 0 := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    simp only [distanceFormula, Nat.succ_ne_zero, hk0, if_false]
    rw [htail]
    ring

private theorem weighted_recurrence_of_adjacent (a f : ℕ → ℝ) (N : ℕ)
    (ha0 : a 0 = 0) (hf0 : f 0 = 0)
    (hstep : ∀ k : ℕ, k < N → f (k + 1) = a (k + 1) + f k - a k / 2) :
    ∀ i : ℕ, i ≤ N → f i = a i +
      ∑ j : Fin i, (1 / 2 : ℝ) ^ (i - j.val) * f j.val := by
  intro i
  induction i with
  | zero => intro _; simp [ha0, hf0]
  | succ k ih =>
      intro hi
      have hk : k < N := by omega
      have hsum : (∑ j : Fin (k + 1), (1 / 2 : ℝ) ^ (k + 1 - j.val) * f j.val) =
          (1 / 2 : ℝ) * (∑ j : Fin k, (1 / 2 : ℝ) ^ (k - j.val) * f j.val) + (1 / 2 : ℝ) * f k := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, pow_one]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have he : k + 1 - j.val = (k - j.val) + 1 := by have hj := j.isLt; omega
        rw [he, pow_succ]
        ring
      rw [hstep k hk, hsum, ih (by omega)]
      ring

private theorem distanceFormula_nonneg (n : ℕ) (q : ℕ → ℝ)
    (hq : ∀ r : ℕ, r < n → 0 ≤ q r) (i : ℕ) (hi : i ≤ n) :
    0 ≤ distanceFormula n q i := by
  classical
  by_cases hi0 : i = 0
  · simp [distanceFormula, hi0]
  · have hni : n - i < n := by omega
    unfold distanceFormula
    rw [if_neg hi0]
    apply add_nonneg
    · exact inv_nonneg.mpr (hq (n - i) hni)
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro r _
      split_ifs
      · exact inv_nonneg.mpr (hq r.val r.isLt)
      · exact le_rfl

private noncomputable def scoreFiberRuntime (n : ℕ) (rate : ℕ → ℝ) (ell : ℕ) : ENNReal := by
  classical
  exact (Fintype.card {x : BitString n // leadingOnes x = ell} : ENNReal)⁻¹ *
    ∑ x : {x : BitString n // leadingOnes x = ell},
      runtimeSup (leadingOnesAdaptiveTransition rate) (leadingOnesTarget n) x.val

private theorem scoreFiberRuntime_terminal (n : ℕ) (rate : ℕ → ℝ) :
    scoreFiberRuntime n rate n = 0 := by
  classical
  unfold scoreFiberRuntime
  have hs : (∑ x : {x : BitString n // leadingOnes x = n},
      runtimeSup (leadingOnesAdaptiveTransition rate) (leadingOnesTarget n) x.val) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : x.val ∈ leadingOnesTarget n := by
      change x.val = allOnes n
      exact (leadingOnes_eq_dim_iff x.val).mp x.property
    have hz : ∀ t : ℕ, finiteHorizonRuntime (leadingOnesAdaptiveTransition rate)
        (leadingOnesTarget n) t x.val = 0 := by
      intro t
      cases t with
      | zero => exact finiteHorizonRuntime_zero _ _ _
      | succ t => exact finiteHorizonRuntime_succ_of_mem _ _ t x.val hx
    unfold runtimeSup
    simp only [hz, ENNReal.ofReal_zero, iSup_const]
  rw [hs, mul_zero]

private theorem scoreFiberRuntime_eq_distanceFormula {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (hexit : ∀ j : ℕ, j < n → 0 < rate j * (1 - rate j) ^ j) (i : ℕ) (hi : i ≤ n) :
    scoreFiberRuntime n rate (n - i) =
      ENNReal.ofReal (distanceFormula n (fun r => rate r * (1 - rate r) ^ r) i) := by
  classical
  by_cases hi0 : i = 0
  · subst i
    simp [distanceFormula, scoreFiberRuntime_terminal]
  · have hni : n - i < n := by omega
    unfold scoreFiberRuntime
    rw [leadingOnesAdaptive_scoreFiber_runtime_eq rate hrate hexit (n - i) hni]
    apply congrArg ENNReal.ofReal
    simp only [distanceFormula, if_neg hi0]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : n - i < r.val
    · simp only [if_pos hr]
      rw [mul_inv_rev]
      ring
    · simp [hr]

/-- Source Lemma3 for genuine conditional-score runtime means. The terminal
mean is zero; its geometric coefficient does not assert a normalized jump law. -/
theorem leadingOnesAdaptive_scoreFiber_runtime_recurrence
    {n : ℕ} [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (hexit : ∀ j : ℕ, j < n → 0 < rate j * (1 - rate j) ^ j)
    (i : ℕ) (hi0 : 0 < i) (hin : i ≤ n) :
    let T : ℕ → ENNReal := fun j =>
      (Fintype.card {x : BitString n // leadingOnes x = n - j} : ENNReal)⁻¹ *
        ∑ x : {x : BitString n // leadingOnes x = n - j},
          runtimeSup (leadingOnesAdaptiveTransition rate) (leadingOnesTarget n) x.val
    T 0 = 0 ∧ T i = ENNReal.ofReal
        ((rate (n - i) * (1 - rate (n - i)) ^ (n - i))⁻¹) +
      ∑ j : Fin i, (1 / 2 : ENNReal) ^ (i - j.val) * T j.val := by
  classical
  let q : ℕ → ℝ := fun r => rate r * (1 - rate r) ^ r
  let f : ℕ → ℝ := distanceFormula n q
  let a : ℕ → ℝ := fun j => if j = 0 then 0 else (q (n - j))⁻¹
  let T : ℕ → ENNReal := fun j => scoreFiberRuntime n rate (n - j)
  change T 0 = 0 ∧ T i = ENNReal.ofReal ((q (n - i))⁻¹) +
    ∑ j : Fin i, (1 / 2 : ENNReal) ^ (i - j.val) * T j.val
  have hactual (j : ℕ) (hj : j ≤ n) : T j = ENNReal.ofReal (f j) :=
    scoreFiberRuntime_eq_distanceFormula rate hrate hexit j hj
  have hstep (k : ℕ) (hk : k < n) : f (k + 1) = a (k + 1) + f k - a k / 2 := by
    simpa only [a, f, Nat.succ_ne_zero, if_false] using distanceFormula_succ n q k hk
  have hreal : f i = (q (n - i))⁻¹ + ∑ j : Fin i, (1 / 2 : ℝ) ^ (i - j.val) * f j.val := by
    have h := weighted_recurrence_of_adjacent a f n (by simp [a])
      (by simp [f, distanceFormula]) hstep i hin
    simpa only [a, if_neg (Nat.ne_of_gt hi0)] using h
  have hfn (j : ℕ) (hj : j ≤ n) : 0 ≤ f j :=
    distanceFormula_nonneg n q (fun r hr => (hexit r hr).le) j hj
  have hni : n - i < n := by omega
  have hA : 0 ≤ (q (n - i))⁻¹ := inv_nonneg.mpr (hexit (n - i) hni).le
  have hterm (j : Fin i) : 0 ≤ (1 / 2 : ℝ) ^ (i - j.val) * f j.val := by
    apply mul_nonneg (pow_nonneg (by norm_num) _)
    apply hfn
    have hj := j.isLt
    omega
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
    simpa only [one_div] using ENNReal_ofReal_half
  have hzero : T 0 = 0 := by
    simpa [f, distanceFormula] using hactual 0 (Nat.zero_le n)
  refine ⟨hzero, ?_⟩
  rw [hactual i hin, hreal,
    ENNReal.ofReal_add hA (Finset.sum_nonneg (fun j _ => hterm j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf]
  congr 1
  exact (hactual j.val (by have hj := j.isLt; omega)).symm

end ECRuntime
