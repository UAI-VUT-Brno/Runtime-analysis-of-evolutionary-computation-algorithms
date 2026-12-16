import ECRuntime.OneMaxSourceHighStart
import ECRuntime.RLSFixedTargetUniformBinomialFormula
import ECRuntime.BinomialHarmonicTargetCorrection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators
open Filter
namespace ECRuntime

/-- The average of a coordinate observable under a finite uniform tuple equals
its one-coordinate uniform average; repetitions are retained. -/
theorem uniformTuple_coordinate_mean {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (f : α → ℝ) :
    (∑ h : ι → α, f (h i)) / (Fintype.card (ι → α) : ℝ) =
      (∑ x : α, f x) / (Fintype.card α : ℝ) := by
  let e := Equiv.funSplitAt i α
  have hs : (∑ h : ι → α, f (h i)) =
      ∑ z : α × ({j : ι // j ≠ i} → α), f z.1 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    rfl
  have hs' : (∑ h : ι → α, f (h i)) =
      (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) * (∑ x : α, f x) := by
    rw [hs, Fintype.sum_prod_type]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [Finset.card_univ]
  have hcN : Fintype.card (ι → α) =
      Fintype.card α * Fintype.card ({j : ι // j ≠ i} → α) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hc : (Fintype.card (ι → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) := by
    exact_mod_cast hcN
  have ha0 : 0 < (Fintype.card α : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hr0 : 0 < (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ({j : ι // j ≠ i} → α))
  rw [hs', hc]
  field_simp [ha0.ne', hr0.ne']

private theorem uniformBitString_lowerTail {n U : ℕ}
    (hn : 0 < n) (hU : (U : ℝ) ≤ (n : ℝ) / 4) :
    (∑ x : BitString n, if oneCount x < U then (1 : ℝ) else 0) /
      (Fintype.card (BitString n) : ℝ) ≤ Real.exp (-(n : ℝ) / 8) := by
  have hUn : U ≤ n := by
    have hh : (U : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    exact_mod_cast hh
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcenter : (n : ℝ) / 2 ≤ ((n - U : ℕ) : ℝ) := by
    rw [Nat.cast_sub hUn]
    linarith
  have hcount : (∑ x : BitString n, if oneCount x ≤ U then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.Icc (n - U) n, (Nat.choose n i : ℝ) := by
    have hevent (x : BitString n) : oneCount x ≤ U ↔ n - U ≤ zeroCount x := by
      have hh := oneCount_add_zeroCount x
      omega
    simp_rw [hevent]
    rw [stage260_sum_by_zeroCount n (fun i => if n - U ≤ i then (1 : ℝ) else 0)]
    have hfilter : (Finset.range (n + 1)).filter (fun i => n - U ≤ i) = Finset.Icc (n - U) n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (∑ x : BitString n, if oneCount x ≤ U then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
      rw [hcard]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : oneCount x < U
      · simp only [if_pos hx, if_pos (Nat.le_of_lt hx), le_refl]
      · by_cases hx' : oneCount x ≤ U <;> simp [hx, hx']
    _ ≤ Real.exp (-2 * (((n - U : ℕ) : ℝ) - (n : ℝ) / 2) ^ 2 / (n : ℝ)) := by
      rw [hcount]
      exact binomial_upperTail_le_gaussian n (n - U) hn hcenter
    _ ≤ Real.exp (-(n : ℝ) / 8) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hN).2
      rw [Nat.cast_sub hUn]
      have hgap : (n : ℝ) / 4 ≤ (n : ℝ) - (U : ℝ) - (n : ℝ) / 2 := by linarith
      have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4) hgap 2
      nlinarith only [hs]

/-- Actual uniform iid initialization has exponentially small probability of
a minimum count below a threshold at most n/4. Repeated samples are retained. -/
theorem uniformHistoryMinimumCount_lowerTail_le {n m U : ℕ}
    (hn : 0 < n) (hU : (U : ℝ) ≤ (n : ℝ) / 4) :
    (∑ h : Fin (m + 1) → BitString n,
      if oneCount (h (historyMinimumCountIndex h)) < U then (1 : ℝ) else 0) /
        (Fintype.card (Fin (m + 1) → BitString n) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  classical
  have hpoint (h : Fin (m + 1) → BitString n) :
      (if oneCount (h (historyMinimumCountIndex h)) < U then (1 : ℝ) else 0) ≤
        ∑ j : Fin (m + 1), if oneCount (h j) < U then (1 : ℝ) else 0 := by
    split_ifs with hh
    · have hs := Finset.single_le_sum
        (f := fun j : Fin (m + 1) => if oneCount (h j) < U then (1 : ℝ) else 0)
        (fun j _ => by positivity) (Finset.mem_univ (historyMinimumCountIndex h))
      simpa only [if_pos hh] using hs
    · exact Finset.sum_nonneg (fun j _ => by positivity)
  calc
    _ ≤ (∑ h : Fin (m + 1) → BitString n,
        ∑ j : Fin (m + 1), if oneCount (h j) < U then (1 : ℝ) else 0) /
        (Fintype.card (Fin (m + 1) → BitString n) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h _ => hpoint h)) (by positivity)
    _ = ∑ j : Fin (m + 1), (∑ x : BitString n, if oneCount x < U then (1 : ℝ) else 0) /
        (Fintype.card (BitString n) : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      exact uniformTuple_coordinate_mean (α := BitString n) j (fun x => if oneCount x < U then (1 : ℝ) else 0)
    _ ≤ ∑ _j : Fin (m + 1), Real.exp (-(n : ℝ) / 8) :=
      Finset.sum_le_sum (fun _ _ => uniformBitString_lowerTail hn hU)
    _ = _ := by simp

/-- For every polynomially bounded number of actual iid initial samples,
the probability of a minimum below the source upper cut tends to zero.
This concentration step is uniform over arbitrary mutation-rate sequences. -/
theorem uniformHistoryMinimumCount_source_lowerTail_tendsto
    (m : ℕ → ℕ) (p : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, ((m n + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ k) :
    Tendsto (fun n : ℕ =>
      let U := ⌊(n : ℝ) / (2 * (max ((n : ℝ) * p n) 1) ^ 2 * Real.log (n : ℝ))⌋₊
      (∑ h : Fin (m n + 1) → BitString n,
        if oneCount (h (historyMinimumCountIndex h)) < U then (1 : ℝ) else 0) /
          (Fintype.card (Fin (m n + 1) → BitString n) : ℝ)) atTop (nhds 0) := by
  have hexp : Tendsto (fun n : ℕ => C * (n : ℝ) ^ k * Real.exp (-(n : ℝ) / 8))
      atTop (nhds 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
      (1 / 8) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    have heq (n : ℕ) : -(1 / 8 : ℝ) * (n : ℝ) = -(n : ℝ) / 8 := by ring
    simpa only [Function.comp_def, Real.rpow_natCast, heq, mul_zero, mul_assoc] using hh.const_mul C
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  apply squeeze_zero'
  · filter_upwards [] with n
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)
  · filter_upwards [hm, hlog, eventually_ge_atTop (1 : ℕ)] with n hmn hln hn
    let A := max ((n : ℝ) * p n) 1
    let U := ⌊(n : ℝ) / (2 * A ^ 2 * Real.log (n : ℝ))⌋₊
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hA : 1 ≤ A := le_max_right _ _
    have hden : 0 < 2 * A ^ 2 * Real.log (n : ℝ) := by positivity
    have hden4 : 4 ≤ 2 * A ^ 2 * Real.log (n : ℝ) := by
      have hsq : 1 ≤ A ^ 2 := one_le_pow₀ hA
      nlinarith [mul_le_mul hsq hln (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg A)]
    have hU : (U : ℝ) ≤ (n : ℝ) / 4 := by
      exact (Nat.floor_le (div_nonneg hN.le hden.le)).trans
        (div_le_div_of_nonneg_left hN.le (by norm_num) hden4)
    exact (uniformHistoryMinimumCount_lowerTail_le (m := m n) (by omega) hU).trans
      (mul_le_mul_of_nonneg_right hmn (Real.exp_pos _).le)
  · exact hexp

end ECRuntime
