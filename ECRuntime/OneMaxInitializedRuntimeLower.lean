import ECRuntime.OneMaxUniformInitializationConcentration

open scoped BigOperators ENNReal
open Filter
namespace ECRuntime

private theorem uniform_good_average_lower {α : Type*} [Fintype α] [Nonempty α]
    (good : α → Prop) [DecidablePred good] (F : α → ENNReal) (G : ENNReal)
    (e : ℝ) (hbad : (∑ x, if good x then (0 : ℝ) else 1) /
      (Fintype.card α : ℝ) ≤ e) (hgood : ∀ x, good x → G ≤ F x) :
    ENNReal.ofReal (1 - e) * G ≤ (Fintype.card α : ENNReal)⁻¹ * ∑ x, F x := by
  have hK : 0 < (Fintype.card α : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hsum : (∑ x, if good x then (1 : ℝ) else 0) +
      (∑ x, if good x then (0 : ℝ) else 1) = (Fintype.card α : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hp (x : α) : (if good x then (1 : ℝ) else 0) +
        (if good x then (0 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hprob : 1 - e ≤ (∑ x, if good x then (1 : ℝ) else 0) /
      (Fintype.card α : ℝ) := by
    have he := (div_le_iff₀ hK).1 hbad
    apply (le_div_iff₀ hK).2
    nlinarith only [he, hsum]
  have hnorm : ENNReal.ofReal ((∑ x, if good x then (1 : ℝ) else 0) /
      (Fintype.card α : ℝ)) * G =
      (Fintype.card α : ENNReal)⁻¹ * ∑ x, if good x then G else 0 := by
    rw [ENNReal.ofReal_div_of_pos hK,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
    simp only [ENNReal.ofReal_natCast, apply_ite ENNReal.ofReal, ENNReal.ofReal_one,
      ENNReal.ofReal_zero, div_eq_mul_inv]
    rw [mul_right_comm, Finset.sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
    exact mul_comm _ _
  calc
    _ ≤ ENNReal.ofReal ((∑ x, if good x then (1 : ℝ) else 0) /
        (Fintype.card α : ℝ)) * G := mul_le_mul_left (ENNReal.ofReal_le_ofReal hprob) G
    _ = _ := hnorm
    _ ≤ _ := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hx
      · exact hgood x hx
      · exact zero_le

/-- Actual uniform best-of-m+1 initialization inherits the source high-start
runtime lower bound, with its derived finite initialization error. Extended
runtimes and repeated samples are retained; no finite-mean premise is used. -/
theorem minOneMaxSource_uniformInitialization_eventual_runtimeLower
    (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p →
      p ≤ C * (n : ℝ) ^ (-(2 / 3 : ℝ) - eps) →
      let M := min (Real.log (n : ℝ)) (Real.log (1 / (p ^ 3 * (n : ℝ) ^ 2))) -
        3 * Real.log (Real.log (n : ℝ)) - Real.log 8
      let delta := p * (1 - p) ^ n *
        (Real.exp (3 / Real.log (n : ℝ)) / (1 - 1 / Real.log (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ) ^ 3)
      ∀ m : ℕ,
        ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8)) *
          ENNReal.ofReal (M / delta) ≤
        (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ *
          ∑ h : Fin (m + 1) → BitString n,
            runtimeSup (onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)))
              {allZeros n} (h (historyMinimumCountIndex h)) := by
  classical
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  filter_upwards [minOneMaxSource_highStart_eventual_runtimeLower C eps hC heps,
    hlog, eventually_ge_atTop (1 : ℕ)] with n hr hln hn
  intro p hp0 hsrc
  let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA : 1 ≤ max ((n : ℝ) * p) 1 := le_max_right _ _
  have hden : 0 < 2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ) := by positivity
  have hden4 : 4 ≤ 2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ) := by
    have hsq : 1 ≤ (max ((n : ℝ) * p) 1) ^ 2 := one_le_pow₀ hA
    nlinarith [mul_le_mul hsq hln (by norm_num : (0 : ℝ) ≤ 2)
      (sq_nonneg (max ((n : ℝ) * p) 1))]
  have hU : (U : ℝ) ≤ (n : ℝ) / 4 :=
    (Nat.floor_le (div_nonneg hN.le hden.le)).trans
      (div_le_div_of_nonneg_left hN.le (by norm_num) hden4)
  dsimp only
  intro m
  apply uniform_good_average_lower
    (good := fun h : Fin (m + 1) → BitString n => U ≤ oneCount (h (historyMinimumCountIndex h)))
  · have hb := uniformHistoryMinimumCount_lowerTail_le (m := m) (by omega : 0 < n) hU
    simpa only [← not_le, ite_not] using hb
  · intro h hh
    exact hr p hp0 hsrc (h (historyMinimumCountIndex h)) hh

end ECRuntime
