import ECRuntime.OneMaxIndependentBitSharpDrift

open scoped BigOperators
namespace ECRuntime

private theorem sourceInterval_productBounds
    (N I p L : ℝ) (hN : 0 < N) (hp : 0 ≤ p) (hL : 0 < L)
    (hi : I ≤ N / (2 * (max (N * p) 1) ^ 2 * L)) :
    I * p ≤ 1 / (2 * L) ∧ N * I * p ^ 2 ≤ 1 / (2 * L) := by
  let a := N * p
  let A := max a 1
  have ha : 0 ≤ a := mul_nonneg hN.le hp
  have hA1 : 1 ≤ A := le_max_right a 1
  have haA : a ≤ A := le_max_left a 1
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) hA1
  have hAsq : A ≤ A ^ 2 := by
    have hh := mul_nonneg hA.le (sub_nonneg.mpr hA1)
    nlinarith only [hh]
  have haAsq : a ≤ A ^ 2 := haA.trans hAsq
  have haa : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha haA 2
  have hd : 0 < 2 * A ^ 2 * L := by positivity
  have h2L : 0 < 2 * L := by positivity
  have hi' : I ≤ N / (2 * A ^ 2 * L) := hi
  constructor
  · calc
      I * p ≤ (N / (2 * A ^ 2 * L)) * p := mul_le_mul_of_nonneg_right hi' hp
      _ = a / (2 * A ^ 2 * L) := by dsimp only [a]; ring
      _ ≤ 1 / (2 * L) := by
        apply (div_le_div_iff₀ hd h2L).2
        have hh := mul_le_mul_of_nonneg_right haAsq h2L.le
        nlinarith only [hh]
  · calc
      N * I * p ^ 2 ≤ N * (N / (2 * A ^ 2 * L)) * p ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hN.le) (sq_nonneg p)
      _ = a ^ 2 / (2 * A ^ 2 * L) := by dsimp only [a]; ring
      _ ≤ 1 / (2 * L) := by
        apply (div_le_div_iff₀ hd h2L).2
        have hh := mul_le_mul_of_nonneg_right haa h2L.le
        nlinarith only [hh]

/-- Actual selected-kernel relative mean drift on the source upper interval.
All interval product estimates are derived, rather than assumed drift oracles. -/
theorem minOneMax_expectedProgress_le_uniformRelative {n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2)
    (hlog : 0 < Real.log (n : ℝ)) (x : BitString n)
    (hi0 : 0 < oneCount x)
    (hi : oneCount x ≤ ⌊(n : ℝ) /
      (2 * (max ((n : ℝ) * p) 1) ^ 2 * Real.log (n : ℝ))⌋₊) :
    (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        ((oneCount x : ℝ) - (oneCount y : ℝ))) ≤
      (oneCount x : ℝ) * p * (1 - p) ^ n *
        Real.exp (3 / Real.log (n : ℝ)) := by
  let N : ℝ := n
  let I : ℝ := oneCount x
  let L : ℝ := Real.log N
  let q : ℝ := 1 - p
  let t : ℝ := I * p ^ 2 / q ^ 2
  let b : ℝ := q + I * p ^ 2 / q
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hI : 0 < I := by dsimp [I]; exact_mod_cast hi0
  have hL : 0 < L := hlog
  have hqHalf : (1 / 2 : ℝ) ≤ q := by dsimp [q]; linarith
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hqHalf
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hI.le (sq_nonneg p)) (sq_nonneg q)
  have hb : b = q * (1 + t) := by
    dsimp only [b, t]
    field_simp [hq.ne']
  have hbpos : 0 < b := by rw [hb]; positivity
  have hden : 0 < 2 * (max (N * p) 1) ^ 2 * L := by
    have hA : 0 < max (N * p) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  have hfloor : (⌊N / (2 * (max (N * p) 1) ^ 2 * L)⌋₊ : ℝ) ≤
      N / (2 * (max (N * p) 1) ^ 2 * L) := Nat.floor_le (div_nonneg hN.le hden.le)
  have hicast : I ≤ (⌊N / (2 * (max (N * p) 1) ^ 2 * L)⌋₊ : ℝ) := by
    dsimp only [I, L, N]
    exact_mod_cast hi
  have hproducts := sourceInterval_productBounds N I p L hN hp0.le hL (hicast.trans hfloor)
  have hip : I * p ≤ 1 / (2 * L) := hproducts.1
  have hnip : N * I * p ^ 2 ≤ 1 / (2 * L) := hproducts.2
  have h2ip : 2 * I * p ≤ 1 / L := by
    calc
      _ = 2 * (I * p) := by ring
      _ ≤ 2 * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hip (by norm_num)
      _ = _ := by field_simp [hL.ne']
  have hqinv : 1 / q ^ 2 ≤ (4 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hq 2)).2
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hqHalf 2
    nlinarith only [hh]
  have hnt : N * t ≤ 2 / L := by
    calc
      _ = (N * I * p ^ 2) * (1 / q ^ 2) := by dsimp only [t]; ring
      _ ≤ (1 / (2 * L)) * 4 := mul_le_mul hnip hqinv (by positivity) (by positivity)
      _ = _ := by field_simp [hL.ne']; ring
  have hlogq : -2 * p ≤ Real.log q := by
    have hh := Real.one_sub_inv_le_log_of_pos hq
    have hfrac : p / q ≤ 2 * p := by
      apply (div_le_iff₀ hq).2
      dsimp only [q]
      have hprod := mul_nonneg hp0.le (show 0 ≤ 1 - 2 * p by linarith)
      nlinarith only [hprod]
    have hid : 1 - q⁻¹ = -p / q := by
      calc
        _ = (q - 1) / q := by field_simp
        _ = _ := by congr 1; dsimp only [q]; ring
    rw [hid, neg_div] at hh
    linarith
  have hlogt : Real.log (1 + t) ≤ t := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
    linarith
  have hlogb : Real.log b ≤ Real.log q + t := by
    rw [hb, Real.log_mul hq.ne' (show 1 + t ≠ 0 by linarith)]
    exact add_le_add_right hlogt _
  have hIN : I ≤ N := by dsimp only [I, N]; exact_mod_cast oneCount_le x
  have hexponent : (N - I) * Real.log b ≤ N * Real.log q + 3 / L := by
    have hh1 := mul_le_mul_of_nonneg_left hlogb (sub_nonneg.mpr hIN)
    have hh2 := mul_le_mul_of_nonneg_left hlogq hI.le
    have hh3 : (N - I) * t ≤ N * t :=
      mul_le_mul_of_nonneg_right (by linarith : N - I ≤ N) ht
    have hsum : 1 / L + 2 / L = 3 / L := by ring
    nlinarith only [hh1, hh2, hh3, h2ip, hnt, hsum]
  have hdcast : ((n - oneCount x : ℕ) : ℝ) = N - I := by
    simp only [N, I, Nat.cast_sub (oneCount_le x)]
  have hpower : b ^ (n - oneCount x) ≤ q ^ n * Real.exp (3 / L) := by
    calc
      _ = Real.exp (((n - oneCount x : ℕ) : ℝ) * Real.log b) := by
        rw [Real.exp_nat_mul, Real.exp_log hbpos]
      _ ≤ Real.exp (N * Real.log q + 3 / L) := by
        apply Real.exp_le_exp.mpr
        rw [hdcast]
        exact hexponent
      _ = _ := by
        rw [Real.exp_add]
        have hh : Real.exp (N * Real.log q) = q ^ n := by
          simpa only [N, Real.exp_log hq] using (Real.exp_nat_mul (Real.log q) n)
        rw [hh]
  have hsource := (minOneMax_expectedProgress_le_witt hp0 (by linarith : p < 1) x).2
  change _ ≤ I * p * b ^ (n - oneCount x) at hsource
  change _ ≤ I * p * q ^ n * Real.exp (3 / L)
  calc
    _ ≤ I * p * b ^ (n - oneCount x) := hsource
    _ ≤ I * p * (q ^ n * Real.exp (3 / L)) :=
      mul_le_mul_of_nonneg_left hpower (mul_nonneg hI.le hp0.le)
    _ = _ := by ring

end ECRuntime
