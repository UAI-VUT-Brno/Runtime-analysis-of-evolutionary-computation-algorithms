import ECRuntime.WittStandardPotential
import Mathlib

open scoped BigOperators

namespace ECRuntime

/-!
# Stage 42: mutation-rate parameterized Witt potential

The compiler-promoted Stage 30--41 line uses Witt's refined potential at the standard
mutation rate `p = 1/n`.  The next literature target is the fixed-scale regime
`p = c/n`, whose sharp leading runtime constant is obtained from the exact singleton
rate `p (1-p)^(n-1)`.  The geometric cancellation in the standard-rate proof is not
specific to `1/n`; what it really needs is a potential base reciprocal to the one-bit
survival probability.

This module isolates that reusable finite-dimensional structure.  For arbitrary
`0 <= p < 1`, define

`base(p) = (1-p)^(-1)`

and keep the same strict-weight exponent already verified for the standard potential.
The resulting coefficient at coordinate `i` is therefore

`base(p)^(wittStandardExponent w i)`.

The module proves positivity, monotonicity, target characterization, a finite global
envelope, and the exact reciprocal survival identity.  It also proves that at
`p = 1/n` this parameterized potential is exactly the already promoted standard Witt
potential.  No drift or acceptance case analysis is generalized in this stage.
-/

/-- Geometric base reciprocal to the one-bit survival probability. -/
noncomputable def wittMutationBase (p : ℝ) : ℝ :=
  (1 - p)⁻¹

/-- Mutation-rate parameterized Witt coefficient. -/
noncomputable def wittMutationPotentialWeight {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  wittMutationBase p ^ wittStandardExponent w i

/-- Mutation-rate parameterized Witt error potential. -/
noncomputable def wittMutationLinearPotential {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) : ℝ :=
  linearErrorPotential (wittMutationPotentialWeight p w) x

/-- Strictly subunit mutation probability gives positive survival probability. -/
theorem wittMutation_survival_pos {p : ℝ} (hp1 : p < 1) :
    0 < 1 - p := by
  linarith

/-- The parameterized base is positive for every `p < 1`. -/
theorem wittMutationBase_pos {p : ℝ} (hp1 : p < 1) :
    0 < wittMutationBase p := by
  unfold wittMutationBase
  exact inv_pos.mpr (wittMutation_survival_pos hp1)

/-- For `0 <= p < 1`, the parameterized base is at least one. -/
theorem one_le_wittMutationBase {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 ≤ wittMutationBase p := by
  have hsurvPos : 0 < 1 - p := wittMutation_survival_pos hp1
  have hsurvLe : 1 - p ≤ 1 := by linarith
  have hbaseNonneg : 0 ≤ (1 - p)⁻¹ :=
    inv_nonneg.mpr hsurvPos.le
  have hmul := mul_le_mul_of_nonneg_left hsurvLe hbaseNonneg
  have hsurvNe : 1 - p ≠ 0 := ne_of_gt hsurvPos
  unfold wittMutationBase
  rw [inv_mul_cancel₀ hsurvNe, mul_one] at hmul
  exact hmul

/-- The base is exactly reciprocal to survival. -/
theorem wittMutationBase_mul_survival {p : ℝ} (hp1 : p < 1) :
    wittMutationBase p * (1 - p) = 1 := by
  unfold wittMutationBase
  exact inv_mul_cancel₀ (ne_of_gt (wittMutation_survival_pos hp1))

/-- Reciprocal cancellation lifts exactly to every natural power. -/
theorem wittMutationBase_pow_mul_survival_pow
    {p : ℝ} (hp1 : p < 1) (k : ℕ) :
    wittMutationBase p ^ k * (1 - p) ^ k = 1 := by
  rw [← mul_pow, wittMutationBase_mul_survival hp1]
  simp

/-- Equal objective coefficients receive equal parameterized Witt coefficients. -/
theorem wittMutationPotentialWeight_eq_of_weight_eq {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) {i j : Fin n} (hij : w i = w j) :
    wittMutationPotentialWeight p w i = wittMutationPotentialWeight p w j := by
  unfold wittMutationPotentialWeight
  rw [wittStandardExponent_eq_of_weight_eq w hij]

/-- Parameterized Witt coefficients are monotone in the objective coefficients. -/
theorem wittMutationPotentialWeight_mono_of_weight_le {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) {i j : Fin n} (hij : w i ≤ w j) :
    wittMutationPotentialWeight p w i ≤ wittMutationPotentialWeight p w j := by
  unfold wittMutationPotentialWeight
  exact (pow_right_mono₀ (one_le_wittMutationBase hp0 hp1))
    (wittStandardExponent_mono_of_weight_le w hij)

/-- Ordered objectives give nonincreasing parameterized Witt coefficients. -/
theorem wittMutationPotentialWeight_nonincreasing {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (hw : NonincreasingLinearWeights w)
    {i j : Fin n} (hij : i.val ≤ j.val) :
    wittMutationPotentialWeight p w j ≤ wittMutationPotentialWeight p w i := by
  exact wittMutationPotentialWeight_mono_of_weight_le hp0 hp1 w (hw i j hij)

/-- Every parameterized Witt coefficient is at least one. -/
theorem one_le_wittMutationPotentialWeight {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (i : Fin n) :
    1 ≤ wittMutationPotentialWeight p w i := by
  unfold wittMutationPotentialWeight
  exact one_le_pow₀ (one_le_wittMutationBase hp0 hp1)

/-- Every parameterized Witt coefficient is strictly positive. -/
theorem wittMutationPotentialWeight_pos {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (i : Fin n) :
    0 < wittMutationPotentialWeight p w i := by
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_wittMutationPotentialWeight hp0 hp1 w i)

/-- Every coefficient lies below the full geometric envelope. -/
theorem wittMutationPotentialWeight_le_fullPower {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (i : Fin n) :
    wittMutationPotentialWeight p w i ≤ wittMutationBase p ^ (n - 1) := by
  unfold wittMutationPotentialWeight
  exact (pow_right_mono₀ (one_le_wittMutationBase hp0 hp1))
    (wittStandardExponent_le_pred w i)

/-- The parameterized Witt potential is nonnegative. -/
theorem wittMutationLinearPotential_nonneg {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (x : BitString n) :
    0 ≤ wittMutationLinearPotential p w x := by
  unfold wittMutationLinearPotential
  exact linearErrorPotential_nonneg
    (wittMutationPotentialWeight p w)
    (fun i => (wittMutationPotentialWeight_pos hp0 hp1 w i).le) x

/-- The parameterized Witt potential vanishes at the all-ones optimum. -/
@[simp] theorem wittMutationLinearPotential_allOnes {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) :
    wittMutationLinearPotential p w (allOnes n) = 0 := by
  simp [wittMutationLinearPotential]

/-- Hamming error lower-bounds the parameterized Witt potential. -/
theorem zeroCount_le_wittMutationLinearPotential {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (x : BitString n) :
    (zeroCount x : ℝ) ≤ wittMutationLinearPotential p w x := by
  unfold wittMutationLinearPotential
  exact zeroCount_le_linearErrorPotential
    (wittMutationPotentialWeight p w)
    (one_le_wittMutationPotentialWeight hp0 hp1 w) x

/-- The parameterized Witt potential is bounded by `n` times the full geometric envelope. -/
theorem wittMutationLinearPotential_le_n_mul_fullPower {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (x : BitString n) :
    wittMutationLinearPotential p w x ≤
      (n : ℝ) * wittMutationBase p ^ (n - 1) := by
  unfold wittMutationLinearPotential linearErrorPotential
  have hfullNonneg : 0 ≤ wittMutationBase p ^ (n - 1) :=
    (pow_nonneg (wittMutationBase_pos hp1).le _)
  calc
    (∑ i : Fin n,
        wittMutationPotentialWeight p w i * bitValueReal (!(x i))) ≤
      ∑ _i : Fin n, wittMutationBase p ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        cases hxi : x i <;>
          simp [bitValueReal,
            wittMutationPotentialWeight_le_fullPower hp0 hp1 w i,
            hfullNonneg]
    _ = (n : ℝ) * wittMutationBase p ^ (n - 1) := by
      simp [nsmul_eq_mul]

/-- The parameterized potential vanishes exactly at the all-ones optimum. -/
theorem wittMutationLinearPotential_eq_zero_iff {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (x : BitString n) :
    wittMutationLinearPotential p w x = 0 ↔ x = allOnes n := by
  constructor
  · intro hx
    have hzreal : (zeroCount x : ℝ) ≤ 0 := by
      have hzero := zeroCount_le_wittMutationLinearPotential hp0 hp1 w x
      simpa [hx] using hzero
    have hzle : zeroCount x ≤ 0 := by
      exact_mod_cast hzreal
    have hz : zeroCount x = 0 := by omega
    exact (zeroCount_eq_zero_iff_allOnes x).mp hz
  · intro hx
    subst x
    exact wittMutationLinearPotential_allOnes p w

/-- Every non-optimal state has parameterized Witt potential at least one. -/
theorem one_le_wittMutationLinearPotential_of_ne_allOnes {n : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (w : Fin n → ℝ) (x : BitString n) (hx : x ≠ allOnes n) :
    1 ≤ wittMutationLinearPotential p w x := by
  have hz : zeroCount x ≠ 0 := by
    intro hz0
    exact hx ((zeroCount_eq_zero_iff_allOnes x).mp hz0)
  have honeNat : 1 ≤ zeroCount x := Nat.one_le_iff_ne_zero.mpr hz
  have honeReal : (1 : ℝ) ≤ (zeroCount x : ℝ) := by
    exact_mod_cast honeNat
  exact honeReal.trans (zeroCount_le_wittMutationLinearPotential hp0 hp1 w x)

/-- On equal-weight objectives, every parameterized Witt coefficient is one. -/
theorem wittMutationPotentialWeight_eq_one_of_all_equal {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hEq : ∀ i j, w i = w j) (i : Fin n) :
    wittMutationPotentialWeight p w i = 1 := by
  simp [wittMutationPotentialWeight,
    wittStandardExponent_eq_zero_of_all_equal w hEq i]

/-- On equal-weight objectives, the parameterized potential is exactly Hamming error. -/
theorem wittMutationLinearPotential_eq_zeroCount_of_all_equal {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hEq : ∀ i j, w i = w j) (x : BitString n) :
    wittMutationLinearPotential p w x = (zeroCount x : ℝ) := by
  rw [zeroCount_cast_eq_sum_bitValueReal_not]
  unfold wittMutationLinearPotential linearErrorPotential
  apply Finset.sum_congr rfl
  intro i hi
  rw [wittMutationPotentialWeight_eq_one_of_all_equal p w hEq i]
  ring

/-! ## Recovery of the compiler-promoted standard-rate potential -/

/-- At `p=1/n`, the parameterized reciprocal-survival base equals the Stage-30 base. -/
theorem wittMutationBase_standardMutationRate_eq_wittStandardBase
    {n : ℕ} (hn : 2 ≤ n) :
    wittMutationBase (standardMutationRate n) = wittStandardBase n := by
  have hstd := wittStandardBase_mul_standardSurvival hn
  have hnpos : 0 < n := by omega
  have hnrealPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have honeLtN : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 1 < n)
  have hrateLt : standardMutationRate n < 1 := by
    rw [standardMutationRate, if_neg (Nat.ne_of_gt hnpos)]
    rw [show (n : ℝ)⁻¹ = 1 / (n : ℝ) by simp]
    exact (div_lt_one hnrealPos).2 honeLtN
  have hsurvPos : 0 < 1 - standardMutationRate n := by linarith
  have hsurvNe : 1 - standardMutationRate n ≠ 0 := ne_of_gt hsurvPos
  unfold wittMutationBase
  calc
    (1 - standardMutationRate n)⁻¹ =
        1 / (1 - standardMutationRate n) := by simp
    _ = wittStandardBase n := (div_eq_iff hsurvNe).2 hstd.symm

/-- At the standard rate, every parameterized coefficient is exactly the Stage-30 coefficient. -/
theorem wittMutationPotentialWeight_standardMutationRate_eq_wittStandardPotentialWeight
    {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) (i : Fin n) :
    wittMutationPotentialWeight (standardMutationRate n) w i =
      wittStandardPotentialWeight w i := by
  unfold wittMutationPotentialWeight wittStandardPotentialWeight
  rw [wittMutationBase_standardMutationRate_eq_wittStandardBase hn]

/-- Hence the complete parameterized potential recovers the promoted standard potential exactly. -/
theorem wittMutationLinearPotential_standardMutationRate_eq_wittStandardLinearPotential
    {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) (x : BitString n) :
    wittMutationLinearPotential (standardMutationRate n) w x =
      wittStandardLinearPotential w x := by
  unfold wittMutationLinearPotential wittStandardLinearPotential
  apply congrArg (fun g : Fin n → ℝ => linearErrorPotential g x)
  funext i
  exact wittMutationPotentialWeight_standardMutationRate_eq_wittStandardPotentialWeight
    hn w i


/-- Exact source adaptive coefficients, written as a nonempty suffix minimum. -/
noncomputable def wittAdaptivePotentialWeight {n : ℕ}
    (p alpha : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact w i * ((Finset.univ.filter (fun j : Fin n => i ≤ j)).inf'
    ⟨i, by simp⟩ (fun j =>
      (1 + alpha * p / (1 - p) ^ (n - 1)) ^ (n - 1 - j.val) / w j))

/-- Source min recursion, coefficient bounds and attained-cap ratio geometry
for the full mutation-rate domain of the general upper theorem. -/
theorem wittAdaptivePotentialWeight_geometry {n : ℕ} {p alpha : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (horder : NonincreasingLinearWeights w) :
    let B : ℝ := 1 + alpha * p / (1 - p) ^ (n - 1)
    let G : Fin n → ℝ := fun i => B ^ (n - 1 - i.val)
    let g := wittAdaptivePotentialWeight p alpha w
    (∀ i, 1 ≤ g i ∧ g i ≤ G i) ∧
      (∀ i j, i ≤ j → g i / w i ≤ g j / w j ∧ g j ≤ g i) ∧
      (∀ i j, j.val = i.val + 1 → g i = min (G i) (g j * w i / w j)) ∧
      ∀ i, ∃ k, i ≤ k ∧ g k = G k ∧ g i / w i = G k / w k ∧
        ∀ j, j ≤ k → g j / w j ≤ g i / w i := by
  classical
  let B : ℝ := 1 + alpha * p / (1 - p) ^ (n - 1)
  let G : Fin n → ℝ := fun i => B ^ (n - 1 - i.val)
  let S : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => i ≤ j)
  have hS (i : Fin n) : (S i).Nonempty := ⟨i, by simp [S]⟩
  let rho : Fin n → ℝ := fun i => (S i).inf' (hS i) (fun j => G j / w j)
  let g := wittAdaptivePotentialWeight p alpha w
  have hg (i : Fin n) : g i = w i * rho i := rfl
  have hB : 1 ≤ B := by
    have ha0 : 0 ≤ alpha := by linarith only [ha]
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hh : 0 ≤ alpha * p / (1 - p) ^ (n - 1) := by positivity
    dsimp only [B]
    linarith only [hh]
  have hG1 (i : Fin n) : 1 ≤ G i := one_le_pow₀ hB
  have hGp (i : Fin n) : 0 < G i := lt_of_lt_of_le zero_lt_one (hG1 i)
  have hGmono (i j : Fin n) (hij : i ≤ j) : G j ≤ G i := by
    apply pow_le_pow_right₀ hB
    have hij' : i.val ≤ j.val := hij
    omega
  have hrle (i j : Fin n) (hij : i ≤ j) : rho i ≤ G j / w j :=
    Finset.inf'_le _ (by simp [S, hij])
  have hrmono (i j : Fin n) (hij : i ≤ j) : rho i ≤ rho j := by
    apply Finset.le_inf'
    intro k hk
    exact hrle i k (hij.trans (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk))
  have hratt (i : Fin n) : ∃ k, i ≤ k ∧ rho i = G k / w k := by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_inf' (hS i) (fun j => G j / w j)
    exact ⟨k, (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk), he⟩
  have hrpos (i : Fin n) : 0 < rho i := by
    obtain ⟨k, _, hk⟩ := hratt i
    rw [hk]
    exact div_pos (hGp k) (hw k)
  have hratio (i : Fin n) : g i / w i = rho i := by
    rw [hg]
    exact mul_div_cancel_left₀ _ (hw i).ne'
  have hupper (i : Fin n) : g i ≤ G i := by
    calc
      g i = w i * rho i := hg i
      _ ≤ w i * (G i / w i) := mul_le_mul_of_nonneg_left (hrle i i le_rfl) (hw i).le
      _ = G i := by field_simp [(hw i).ne']
  have hlower (i : Fin n) : 1 ≤ g i := by
    have hrlo : 1 / w i ≤ rho i := by
      apply Finset.le_inf'
      intro j hj
      have hij : i ≤ j := by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      apply (div_le_div_iff₀ (hw i) (hw j)).2
      have hweights : w j ≤ w i := horder i j hij
      have hh := mul_le_mul_of_nonneg_right (hG1 j) (hw i).le
      nlinarith only [hweights, hh]
    calc
      1 = w i * (1 / w i) := by field_simp [(hw i).ne']
      _ ≤ w i * rho i := mul_le_mul_of_nonneg_left hrlo (hw i).le
      _ = g i := (hg i).symm
  have hgmono (i j : Fin n) (hij : i ≤ j) : g j ≤ g i := by
    obtain ⟨k, hik, hk⟩ := hratt i
    by_cases hjk : j ≤ k
    · calc
        g j = w j * rho j := hg j
        _ ≤ w j * (G k / w k) := mul_le_mul_of_nonneg_left (hrle j k hjk) (hw j).le
        _ ≤ w i * (G k / w k) := mul_le_mul_of_nonneg_right (horder i j hij)
          (div_nonneg (hGp k).le (hw k).le)
        _ = g i := by rw [hg, hk]
    · have hkj : k ≤ j := le_of_not_ge hjk
      have hcap : G k ≤ g i := by
        calc
          G k = w k * (G k / w k) := by field_simp [(hw k).ne']
          _ ≤ w i * (G k / w k) := mul_le_mul_of_nonneg_right (horder i k hik)
            (div_nonneg (hGp k).le (hw k).le)
          _ = g i := by rw [hg, hk]
      exact (hupper j).trans ((hGmono k j hkj).trans hcap)
  refine ⟨fun i => ⟨hlower i, hupper i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact ⟨by rw [hratio, hratio]; exact hrmono i j hij, hgmono i j hij⟩
  · intro i j hadj
    have hij : i ≤ j := by show i.val ≤ j.val; omega
    have hmin : rho i = min (G i / w i) (rho j) := by
      apply le_antisymm (le_min (hrle i i le_rfl) (hrmono i j hij))
      apply Finset.le_inf'
      intro k hk
      have hik : i ≤ k := by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk
      by_cases hki : k = i
      · subst k; exact min_le_left _ _
      · have hjk : j ≤ k := by
          show j.val ≤ k.val
          have hlt : i < k := lt_of_le_of_ne hik (Ne.symm hki)
          have hlt' : i.val < k.val := hlt
          omega
        exact (min_le_right _ _).trans (hrle j k hjk)
    calc
      g i = w i * min (G i / w i) (rho j) := by rw [hg, hmin]
      _ = min (G i) (g j * w i / w j) := by
        rw [mul_min_of_nonneg _ _ (hw i).le]
        congr 1
        · field_simp [(hw i).ne']
        · rw [hg]
          field_simp [(hw j).ne']
  · intro i
    obtain ⟨k, hik, hk⟩ := hratt i
    have hrk : rho k = rho i := le_antisymm ((hrle k k le_rfl).trans hk.ge) (hrmono i k hik)
    refine ⟨k, hik, ?_, ?_, ?_⟩
    · change g k = G k
      rw [hg, hrk, hk]
      field_simp [(hw k).ne']
    · rw [hratio, hk]
    · intro j hjk
      rw [hratio, hratio, hk]
      exact hrle j k hjk


private theorem adaptiveGamma_sum_mul (B : ℝ) (n : ℕ) :
    (∑ i : Fin n, B ^ (n - 1 - i.val)) * (B - 1) = B ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => B ^ (n - 1 - i)) n,
    Finset.sum_range_reflect (fun i => B ^ i) n]
  exact geom_sum_mul B n

/-- Exact pointwise initial logarithmic bound for the source adaptive potential,
retaining the slack needed to recover the source real-threshold tail bound. -/
theorem wittAdaptivePotential_initial_bounds {n : ℕ} (hn : 0 < n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w)
    (x : BitString n) (hx : x ≠ allOnes n) :
    let V := linearErrorPotential (wittAdaptivePotentialWeight p alpha w) x
    let s := (1 - p) ^ (n - 1)
    1 ≤ V ∧ Real.log V ≤ (n : ℝ) * alpha * p / s + Real.log (s / p) - Real.log alpha := by
  classical
  let g := wittAdaptivePotentialWeight p alpha w
  let V : ℝ := linearErrorPotential g x
  let s : ℝ := (1 - p) ^ (n - 1)
  let t : ℝ := alpha * p / s
  let B : ℝ := 1 + t
  have hs : 0 < s := pow_pos (sub_pos.mpr hp1) _
  have halpha : 0 < alpha := lt_trans zero_lt_one ha
  have ht : 0 < t := div_pos (mul_pos halpha hp0) hs
  have hB : 0 < B := by dsimp only [B]; linarith only [ht]
  have hBt : B - 1 = t := by dsimp only [B]; ring
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgeom := wittAdaptivePotentialWeight_geometry hp0 hp1 ha w hw hm
  have hg1 : ∀ i, 1 ≤ g i := fun i => (hgeom.1 i).1
  have hG (i : Fin n) : g i ≤ B ^ (n - 1 - i.val) := (hgeom.1 i).2
  have hz : 1 ≤ zeroCount x := by
    have hne : zeroCount x ≠ 0 := fun h => hx ((zeroCount_eq_zero_iff_allOnes x).1 h)
    omega
  have hV1 : 1 ≤ V :=
    (show (1 : ℝ) ≤ (zeroCount x : ℝ) by exact_mod_cast hz).trans
      (zeroCount_le_linearErrorPotential g hg1 x)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  have hupper : V ≤ ∑ i : Fin n, B ^ (n - 1 - i.val) := by
    dsimp only [V, linearErrorPotential]
    apply Finset.sum_le_sum
    intro i _
    cases hxi : x i with
    | false => simpa [hxi, bitValueReal] using hG i
    | true => simpa [hxi, bitValueReal] using (pow_nonneg hB.le (n - 1 - i.val))
  have hprod : V * t ≤ B ^ n := by
    calc
      _ ≤ (∑ i : Fin n, B ^ (n - 1 - i.val)) * t :=
        mul_le_mul_of_nonneg_right hupper ht.le
      _ = B ^ n - 1 := by
        have hh := adaptiveGamma_sum_mul B n
        rwa [hBt] at hh
      _ ≤ _ := by linarith
  have hlogs : Real.log V + Real.log t ≤ (n : ℝ) * Real.log B := by
    have hh := Real.log_le_log (mul_pos hV ht) hprod
    rwa [Real.log_mul hV.ne' ht.ne', Real.log_pow] at hh
  have hlogB : Real.log B ≤ t := by
    calc
      _ ≤ B - 1 := Real.log_le_sub_one_of_pos hB
      _ = t := hBt
  have hscale := mul_le_mul_of_nonneg_left hlogB hN.le
  have hlogt : Real.log t = Real.log alpha - Real.log (s / p) := by
    dsimp only [t]
    rw [Real.log_div (mul_ne_zero halpha.ne' hp0.ne') hs.ne',
      Real.log_mul halpha.ne' hp0.ne', Real.log_div hs.ne' hp0.ne']
    ring
  change 1 ≤ V ∧ Real.log V ≤ (n : ℝ) * alpha * p / s + Real.log (s / p) - Real.log alpha
  refine ⟨hV1, ?_⟩
  rw [hlogt] at hlogs
  calc
    _ ≤ (n : ℝ) * t + Real.log (s / p) - Real.log alpha := by linarith only [hlogs, hscale]
    _ = _ := by dsimp only [t]; ring

end ECRuntime
