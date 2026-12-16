import ECRuntime.OneMaxUnaryFixedTargetHarmonic
import ECRuntime.OneMaxIndependentBitSharpDrift
import ECRuntime.IndependentBitMaskShell

open scoped BigOperators
namespace ECRuntime

private theorem harmonicReal_tail_le (j d : ℕ) :
    harmonicReal (j + d) - harmonicReal j ≤ (d : ℝ) / (j + 1 : ℕ) := by
  have hs : harmonicReal (j + d) = harmonicReal j +
      ∑ k ∈ Finset.range d, ((j + k + 1 : ℕ) : ℝ)⁻¹ := by
    simp [harmonicReal, harmonic, Finset.sum_range_add, Rat.cast_sum]
  rw [hs, add_sub_cancel_left]
  calc
    _ ≤ ∑ _k ∈ Finset.range d, (((j + 1 : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro k _
      apply inv_anti₀ (by positivity)
      exact_mod_cast (by omega : j + 1 ≤ j + k + 1)
    _ = _ := by simp [div_eq_mul_inv]

private theorem harmonicReal_drop_le {i u v : ℕ} (hui : u ≤ i) :
    harmonicReal i - harmonicReal (i - u + v) ≤ (u : ℝ) / (i - u + 1 : ℕ) := by
  calc
    _ ≤ harmonicReal i - harmonicReal (i - u) :=
      sub_le_sub_left (harmonicReal_mono (by omega : i - u ≤ i - u + v)) _
    _ = harmonicReal ((i - u) + u) - harmonicReal (i - u) := by rw [Nat.sub_add_cancel hui]
    _ ≤ _ := harmonicReal_tail_le (i - u) u

private theorem choose_harmonic_drop_le {i u v : ℕ} (hu : 0 < u) (hui : u ≤ i) :
    (Nat.choose i u : ℝ) * (harmonicReal i - harmonicReal (i - u + v)) ≤
      (Nat.choose i (u - 1) : ℝ) := by
  have hden : 0 < ((i - u + 1 : ℕ) : ℝ) := by positivity
  have hn := Nat.choose_succ_right_eq i (u - 1)
  have hu1 : u - 1 + 1 = u := by omega
  rw [hu1] at hn
  have hsub : i - (u - 1) = i - u + 1 := by omega
  rw [hsub] at hn
  have hid : (Nat.choose i u : ℝ) * (u : ℝ) =
      (Nat.choose i (u - 1) : ℝ) * ((i - u + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (Nat.choose i u : ℝ) * ((u : ℝ) / ((i - u + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonicReal_drop_le hui) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_div_assoc, hid]; exact mul_div_cancel_right₀ _ hden.ne'

private theorem minOneMax_selectedCount_eq_shell {n : ℕ} (x : BitString n) (M : MutationMask n) :
    oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) =
      min (oneCount x) (oneCount x - (oneCoordinateSet x ∩ M).card + ((oneCoordinateSet x)ᶜ ∩ M).card) := by
  classical
  have hu : (oneCoordinateSet x ∩ M).card ≤ oneCount x := by
    calc
      _ ≤ (oneCoordinateSet x).card := Finset.card_le_card Finset.inter_subset_left
      _ = _ := oneCoordinateSet_card x
  have hle : oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) ≤ oneCount x := by
    rw [minOneMax_selected_count]
    exact min_le_left _ _
  have hp := minOneMax_maskProgress_eq_subsetLoss x M
  rw [← Nat.cast_sub hle] at hp
  have hnat : oneCount x - oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) =
      (oneCoordinateSet x ∩ M).card - ((oneCoordinateSet x)ᶜ ∩ M).card := by exact_mod_cast hp
  omega

private theorem minOneMax_harmonicDrift_eq_jointShell {n : ℕ} (p : ℝ) (x : BitString n) :
    (∑ y : BitString n, onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
      (harmonicReal (oneCount x) - harmonicReal (oneCount y))) =
      ∑ u ∈ Finset.range (oneCount x + 1), ∑ v ∈ Finset.range (n - oneCount x + 1),
        (Nat.choose (oneCount x) u : ℝ) * (Nat.choose (n - oneCount x) v : ℝ) *
          p ^ u * (1 - p) ^ (oneCount x - u) * p ^ v * (1 - p) ^ (n - oneCount x - v) *
          (harmonicReal (oneCount x) - harmonicReal (min (oneCount x) (oneCount x - u + v))) := by
  classical
  calc
    _ = ∑ M : MutationMask n, mutationMaskWeight p M *
        (harmonicReal (oneCount x) - harmonicReal (min (oneCount x)
          (oneCount x - (oneCoordinateSet x ∩ M).card + ((oneCoordinateSet x)ᶜ ∩ M).card))) := by
      change (∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x) y *
          (harmonicReal (oneCount x) - harmonicReal (oneCount y))) = _
      rw [pushforwardWeight_expectation]
      apply Finset.sum_congr rfl
      intro M _
      rw [minOneMax_selectedCount_eq_shell]
    _ = _ := by
      have h := independentBitMask_jointCard_sum p (oneCoordinateSet x)
        (fun u v => harmonicReal (oneCount x) - harmonicReal (min (oneCount x) (oneCount x - u + v)))
      simpa only [oneCoordinateSet_card, Finset.card_compl, Fintype.card_fin] using h

private theorem harmonicShell_weight_factor {i N u v : ℕ}
    (hu : 0 < u) (hui : u ≤ i) (hvN : v ≤ N) (p : ℝ) (hp1 : p < 1) :
    p ^ u * (1 - p) ^ (i - u) * p ^ v * (1 - p) ^ (N - v) =
      (p * (1 - p) ^ (i + N - 1)) * (p / (1 - p)) ^ (u - 1 + v) := by
  have hq : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hpExp : u + v = (u - 1 + v) + 1 := by omega
  have hqExp : (i - u) + (N - v) + (u - 1 + v) = i + N - 1 := by omega
  calc
    _ = p ^ (u + v) * (1 - p) ^ ((i - u) + (N - v)) := by rw [pow_add, pow_add]; ring
    _ = (p * (1 - p) ^ ((i - u) + (N - v) + (u - 1 + v))) *
        (p / (1 - p)) ^ (u - 1 + v) := by
      rw [hpExp]
      simp only [pow_succ, pow_add, div_pow]
      field_simp [hq]
    _ = _ := by rw [hqExp]

private theorem normalized_harmonicShell_term_le {i N r v : ℕ}
    (hri : r < i) (hvN : v ≤ N) (hvr : v ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (Nat.choose i (r + 1) : ℝ) * (Nat.choose N v : ℝ) *
      p ^ (r + 1) * (1 - p) ^ (i - (r + 1)) * p ^ v * (1 - p) ^ (N - v) *
      (harmonicReal i - harmonicReal (min i (i - (r + 1) + v))) ≤
      (p * (1 - p) ^ (i + N - 1)) * ((Nat.choose i r : ℝ) * (p / (1 - p)) ^ r) *
        ((Nat.choose N v : ℝ) * (p / (1 - p)) ^ v) := by
  have hui : r + 1 ≤ i := by omega
  have hmin : min i (i - (r + 1) + v) = i - (r + 1) + v := min_eq_right (by omega)
  have hgap : (Nat.choose i (r + 1) : ℝ) *
      (harmonicReal i - harmonicReal (i - (r + 1) + v)) ≤ (Nat.choose i r : ℝ) := by
    simpa using (choose_harmonic_drop_le (i := i) (u := r + 1) (v := v) (by omega) hui)
  let C : ℝ := (Nat.choose N v : ℝ) * p ^ (r + 1) * (1 - p) ^ (i - (r + 1)) *
    p ^ v * (1 - p) ^ (N - v)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    positivity
  have hw := harmonicShell_weight_factor (i := i) (N := N) (u := r + 1) (v := v)
    (by omega) hui hvN p hp1
  simp only [Nat.add_sub_cancel] at hw
  calc
    _ = ((Nat.choose i (r + 1) : ℝ) * (harmonicReal i - harmonicReal (i - (r + 1) + v))) * C := by
      rw [hmin]
      dsimp [C]
      ring
    _ ≤ (Nat.choose i r : ℝ) * C := mul_le_mul_of_nonneg_right hgap hC
    _ = (Nat.choose i r : ℝ) * (Nat.choose N v : ℝ) *
        (p ^ (r + 1) * (1 - p) ^ (i - (r + 1)) * p ^ v * (1 - p) ^ (N - v)) := by dsimp [C]; ring
    _ = _ := by rw [hw, pow_add]; ring

private theorem binomial_partialSum_le_power (N r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ v ∈ Finset.range (r + 1), (Nat.choose N v : ℝ) * t ^ v) ≤ (1 + (N : ℝ) * t) ^ r := by
  calc
    _ ≤ ∑ v ∈ Finset.range (r + 1), (Nat.choose r v : ℝ) * ((N : ℝ) * t) ^ v := by
      apply Finset.sum_le_sum
      intro v hv
      have hvr : v ≤ r := by have h := Finset.mem_range.mp hv; omega
      have hN : (Nat.choose N v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast Nat.choose_le_pow N v
      have hr : (1 : ℝ) ≤ (Nat.choose r v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hvr)
      calc
        _ ≤ (N : ℝ) ^ v * t ^ v := mul_le_mul_of_nonneg_right hN (pow_nonneg ht _)
        _ = ((N : ℝ) * t) ^ v := (mul_pow _ _ _).symm
        _ ≤ _ := by
          have hpow := pow_nonneg (mul_nonneg (Nat.cast_nonneg N) ht) v
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hpow
    _ = ((N : ℝ) * t + 1) ^ r := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro v _
      simp only [one_pow, mul_one]
      ring
    _ = _ := by rw [add_comm]

private theorem harmonic_jointShell_sum_le (i N : ℕ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (N + 1),
      (Nat.choose i u : ℝ) * (Nat.choose N v : ℝ) * p ^ u * (1 - p) ^ (i - u) *
        p ^ v * (1 - p) ^ (N - v) *
        (harmonicReal i - harmonicReal (min i (i - u + v)))) ≤
      (p * (1 - p) ^ (i + N - 1)) *
        (1 + p / (1 - p) + (N : ℝ) * (p / (1 - p)) ^ 2) ^ i := by
  classical
  let s : ℝ := p * (1 - p) ^ (i + N - 1)
  let t : ℝ := p / (1 - p)
  let b : ℝ := t * (1 + (N : ℝ) * t)
  let F : ℕ → ℝ := fun u => ∑ v ∈ Finset.range (N + 1),
    (Nat.choose i u : ℝ) * (Nat.choose N v : ℝ) * p ^ u * (1 - p) ^ (i - u) *
      p ^ v * (1 - p) ^ (N - v) * (harmonicReal i - harmonicReal (min i (i - u + v)))
  have hs : 0 ≤ s := mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have ht : 0 ≤ t := div_nonneg hp0.le (sub_nonneg.mpr hp1.le)
  have hb : 0 ≤ b := mul_nonneg ht (by positivity)
  have hzero : F 0 = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hm : min i (i - 0 + v) = i := min_eq_left (by omega)
    simp only [hm, sub_self, mul_zero]
  have hrow (r : ℕ) (hr : r < i) :
      F (r + 1) ≤ s * ((Nat.choose i r : ℝ) * b ^ r) := by
    let c : ℝ := s * (Nat.choose i r : ℝ) * t ^ r
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) (pow_nonneg ht _)
    have hfirst : F (r + 1) ≤
        ∑ v ∈ Finset.range (N + 1), if v ≤ r then c * ((Nat.choose N v : ℝ) * t ^ v) else 0 := by
      apply Finset.sum_le_sum
      intro v hv
      have hvN : v ≤ N := by have h := Finset.mem_range.mp hv; omega
      by_cases hvr : v ≤ r
      · rw [if_pos hvr]
        have hh := normalized_harmonicShell_term_le hr hvN hvr p hp0 hp1
        simpa only [c, s, t, mul_assoc] using hh
      · rw [if_neg hvr]
        have hm : min i (i - (r + 1) + v) = i := min_eq_left (by omega)
        simp only [hm, sub_self, mul_zero, le_refl]
    have hsub : (Finset.range (N + 1)).filter (fun v => v ≤ r) ⊆ Finset.range (r + 1) := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      exact Finset.mem_range.mpr (by omega)
    calc
      F (r + 1) ≤ ∑ v ∈ Finset.range (N + 1),
          if v ≤ r then c * ((Nat.choose N v : ℝ) * t ^ v) else 0 := hfirst
      _ = ∑ v ∈ (Finset.range (N + 1)).filter (fun v => v ≤ r),
          c * ((Nat.choose N v : ℝ) * t ^ v) := by rw [Finset.sum_filter]
      _ ≤ ∑ v ∈ Finset.range (r + 1), c * ((Nat.choose N v : ℝ) * t ^ v) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro v _ _
        exact mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
      _ = c * ∑ v ∈ Finset.range (r + 1), (Nat.choose N v : ℝ) * t ^ v := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (1 + (N : ℝ) * t) ^ r :=
        mul_le_mul_of_nonneg_left (binomial_partialSum_le_power N r t ht) hc
      _ = _ := by dsimp only [c, b]; rw [mul_pow]; ring
  have hbin : (∑ r ∈ Finset.range (i + 1), (Nat.choose i r : ℝ) * b ^ r) = (1 + b) ^ i := by
    rw [show 1 + b = b + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro r _
    simp only [one_pow, mul_one]
    ring
  change (∑ u ∈ Finset.range (i + 1), F u) ≤ s * (1 + t + (N : ℝ) * t ^ 2) ^ i
  calc
    (∑ u ∈ Finset.range (i + 1), F u) = ∑ r ∈ Finset.range i, F (r + 1) := by
      rw [Finset.sum_range_succ', hzero, add_zero]
    _ ≤ ∑ r ∈ Finset.range i, s * ((Nat.choose i r : ℝ) * b ^ r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact hrow r (Finset.mem_range.mp hr)
    _ = s * ∑ r ∈ Finset.range i, (Nat.choose i r : ℝ) * b ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ s * ∑ r ∈ Finset.range (i + 1), (Nat.choose i r : ℝ) * b ^ r := by
      apply mul_le_mul_of_nonneg_left _ hs
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ i))
      intro r _ _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _)
    _ = _ := by rw [hbin]; congr 1; dsimp only [b]; congr 1; ring

/-- Actual selected harmonic drift, including all accepted multibit moves and
rejected offspring. This is the finite algorithmic core of the P07 lower bound. -/
theorem minOneMax_expectedHarmonicProgress_le {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (x : BitString n) :
    0 ≤ (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ∧
    (∑ y : BitString n,
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))) ≤
      p * (1 - p) ^ (n - 1) *
        (1 + p / (1 - p) + ((n - oneCount x : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ oneCount x := by
  classical
  constructor
  · change 0 ≤ ∑ y : BitString n, pushforwardWeight (mutationMaskWeight p)
      (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x) y *
        (harmonicReal (oneCount x) - harmonicReal (oneCount y))
    rw [pushforwardWeight_expectation]
    apply Finset.sum_nonneg
    intro M _
    have hle : oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M) ≤ oneCount x := by
      rw [minOneMax_selected_count]
      exact min_le_left _ _
    exact mul_nonneg (mutationMaskWeight_nonneg hp0.le hp1.le M)
      (sub_nonneg.mpr (harmonicReal_mono hle))
  · rw [minOneMax_harmonicDrift_eq_jointShell]
    have h := harmonic_jointShell_sum_le (oneCount x) (n - oneCount x) p hp0 hp1
    have hn : oneCount x + (n - oneCount x) = n := by have h := oneCount_le x; omega
    simpa only [hn] using h

/-- Actual selected jumps larger than half the residual distance require the
corresponding number of beneficial flips; the bound includes rejected offspring. -/
theorem minOneMax_largeJumpProbability_le {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : BitString n) :
    (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y else 0) ≤
      (Nat.choose (oneCount x) (oneCount x / 2 + 1) : ℝ) * p ^ (oneCount x / 2 + 1) := by
  classical
  let S := oneCoordinateSet x
  let r := oneCount x / 2 + 1
  have hm := independentBitMask_mixedSubsetMoment p S ∅ ∅
    (by simp) (by simp) (by simp) r
  have hm' : (∑ M : MutationMask n,
      mutationMaskWeight p M * (Nat.choose (S ∩ M).card r : ℝ)) =
      (Nat.choose (oneCount x) r : ℝ) * p ^ r := by
    simpa only [Finset.empty_subset, Finset.disjoint_empty_left, and_self, if_true,
      Finset.card_empty, pow_zero, mul_one, S, oneCoordinateSet_card] using hm
  calc
    _ = ∑ M : MutationMask n, mutationMaskWeight p M *
        (if oneCount x / 2 < oneCount x -
          oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M)
          then (1 : ℝ) else 0) := by
      change (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
        pushforwardWeight (mutationMaskWeight p)
          (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x) y else 0) = _
      have he := pushforwardWeight_expectation (mutationMaskWeight p)
        (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x)
        (fun y => if oneCount x / 2 < oneCount x - oneCount y then (1 : ℝ) else 0)
      simpa only [mul_ite, mul_one, mul_zero] using he
    _ ≤ ∑ M : MutationMask n,
        mutationMaskWeight p M * (Nat.choose (S ∩ M).card r : ℝ) := by
      apply Finset.sum_le_sum
      intro M _
      apply mul_le_mul_of_nonneg_left _ (mutationMaskWeight_nonneg hp0 hp1 M)
      split_ifs with hg
      · have hu : (S ∩ M).card ≤ oneCount x := by
          exact (Finset.card_le_card Finset.inter_subset_left).trans (oneCoordinateSet_card x).le
        rw [minOneMax_selectedCount_eq_shell] at hg
        have hr : r ≤ (S ∩ M).card := by dsimp only [r, S] at *; omega
        exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos hr))
      · positivity
    _ = _ := hm'


private theorem cast_choose_three (j : ℕ) (hj : 2 ≤ j) :
    6 * (Nat.choose j 3 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose j 3
  have h' : (j - 2) * ((j - 1) * j) = 6 * Nat.choose j 3 := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] using h
  have hj1 : 1 ≤ j := by omega
  have hreal := congrArg (fun z : ℕ => (z : ℝ)) h'
  push_cast [Nat.cast_sub hj, Nat.cast_sub hj1] at hreal
  nlinarith only [hreal]

private theorem choose_half_three_le (i : ℕ) (hi : 4 ≤ i) :
    (Nat.choose i 3 : ℝ) ≤ 16 * (Nat.choose (i / 2 + 1) 3 : ℝ) := by
  let m := i / 2 + 1
  have hm : 3 ≤ m := by dsimp [m]; omega
  have him : i ≤ 2 * m - 1 := by dsimp [m]; omega
  have ht : 2 ≤ 2 * m - 1 := by omega
  have hmono : (Nat.choose i 3 : ℝ) ≤ (Nat.choose (2 * m - 1) 3 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 3 him
  have hM : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htop := cast_choose_three (2 * m - 1) ht
  have hbot := cast_choose_three m (by omega)
  have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hsub] at htop
  have hpos : 0 ≤ (m : ℝ) ^ 2 * ((m : ℝ) - 3) := by positivity
  nlinarith only [htop, hbot, hpos, hM, hmono]

private theorem minOneMax_halfJumpProbability_le_third {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : BitString n) (hi : 4 ≤ oneCount x) :
    (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
      onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y else 0) ≤
      16 * p ^ 3 := by
  classical
  let S := oneCoordinateSet x
  let m := oneCount x / 2 + 1
  let C : ℝ := Nat.choose m 3
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos hm3
  have hm := independentBitMask_mixedSubsetMoment p S ∅ ∅
    (by simp) (by simp) (by simp) 3
  have hm' : (∑ M : MutationMask n,
      mutationMaskWeight p M * (Nat.choose (S ∩ M).card 3 : ℝ)) =
      (Nat.choose (oneCount x) 3 : ℝ) * p ^ 3 := by
    simpa only [Finset.empty_subset, Finset.disjoint_empty_left, and_self, if_true,
      Finset.card_empty, pow_zero, mul_one, S, oneCoordinateSet_card] using hm
  have hpush := pushforwardWeight_expectation (mutationMaskWeight p)
    (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x)
    (fun y => if oneCount x / 2 < oneCount x - oneCount y then C else 0)
  have hbound : C *
      (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
        onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y else 0) ≤
        (Nat.choose (oneCount x) 3 : ℝ) * p ^ 3 := by
    calc
      _ = ∑ M : MutationMask n, mutationMaskWeight p M *
          (if oneCount x / 2 < oneCount x -
            oneCount (selectedAfterMask (fun z : BitString n => -(oneCount z : ℝ)) x M)
            then C else 0) := by
        rw [Finset.mul_sum]
        convert hpush using 1
        apply Finset.sum_congr rfl
        intro y _
        simp only [onePlusOneTransition, mul_ite, mul_zero]
        split_ifs <;> ring
      _ ≤ ∑ M : MutationMask n,
          mutationMaskWeight p M * (Nat.choose (S ∩ M).card 3 : ℝ) := by
        apply Finset.sum_le_sum
        intro M _
        apply mul_le_mul_of_nonneg_left _ (mutationMaskWeight_nonneg hp0 hp1 M)
        split_ifs with hg
        · have hu : (S ∩ M).card ≤ oneCount x := by
            exact (Finset.card_le_card Finset.inter_subset_left).trans (oneCoordinateSet_card x).le
          rw [minOneMax_selectedCount_eq_shell] at hg
          have hr : m ≤ (S ∩ M).card := by dsimp only [m, S] at *; omega
          dsimp only [C]
          exact_mod_cast Nat.choose_le_choose 3 hr
        · positivity
      _ = _ := hm'
  have hc := mul_le_mul_of_nonneg_right (choose_half_three_le (oneCount x) hi) (pow_nonneg hp0 3)
  have hfinal : C *
      (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
        onePlusOneTransition p (fun z : BitString n => -(oneCount z : ℝ)) x y else 0) ≤
        C * (16 * p ^ 3) := by
    calc
      _ ≤ _ := hbound
      _ ≤ _ := by simpa only [C, m, mul_assoc, mul_left_comm] using hc
  exact (mul_le_mul_iff_right₀ hC).mp hfinal

/-- Uniform weighted large-jump probability for the actual standard-rate
selected OneMax process, including the low-distance states needed by source T16. -/
theorem minOneMax_weightedLargeJumpProbability_le {n : ℕ} (x : BitString n)
    (hi : 2 ≤ oneCount x) (hhalf : 2 * oneCount x ≤ n) :
    (oneCount x : ℝ) *
      (∑ y : BitString n, if oneCount x / 2 < oneCount x - oneCount y then
        onePlusOneTransition (1 / (n : ℝ))
          (fun z : BitString n => -(oneCount z : ℝ)) x y else 0) ≤
      9 / (n : ℝ) ^ 2 := by
  have hn : 0 < n := by omega
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hp1 : 1 / (n : ℝ) ≤ 1 := by
    have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact (div_le_one hN).mpr hN1
  by_cases hsmall : oneCount x ≤ 3
  · have hb := mul_le_mul_of_nonneg_left (minOneMax_largeJumpProbability_le hp0 hp1 x)
      (Nat.cast_nonneg (oneCount x))
    have hcases : oneCount x = 2 ∨ oneCount x = 3 := by omega
    rcases hcases with h | h <;> rw [h] at hb ⊢ <;> norm_num at hb ⊢ <;>
      simp only [div_eq_mul_inv] at hb ⊢ <;>
      nlinarith [inv_nonneg.mpr (sq_nonneg (n : ℝ))]
  · have hb := mul_le_mul_of_nonneg_left
      (minOneMax_halfJumpProbability_le_third hp0 hp1 x (by omega))
      (Nat.cast_nonneg (oneCount x))
    have hhalf' : 2 * (oneCount x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
    have hp : (oneCount x : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hN]
      nlinarith only [hhalf']
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ 16 * (1 / (n : ℝ)) ^ 2 by positivity)
    calc
      _ ≤ (oneCount x : ℝ) * (16 * (1 / (n : ℝ)) ^ 3) := hb
      _ = ((oneCount x : ℝ) * (1 / (n : ℝ))) * (16 * (1 / (n : ℝ)) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (16 * (1 / (n : ℝ)) ^ 2) := hmul
      _ = 8 / (n : ℝ) ^ 2 := by ring
      _ ≤ _ := by apply div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 9); positivity

/-- Real half-distance controls the lattice correction between logarithmic
and discrete harmonic decrements on actual integer residual counts. -/
theorem log_div_le_half_scaled_harmonicGap
    (i j : ℕ) (hi : 2 ≤ i)
    (hhalf : (i : ℝ) / 2 ≤ (j : ℝ)) (hji : j ≤ i) :
    Real.log ((i : ℝ) / (j : ℝ)) ≤
      (1 + 2 / (i : ℝ)) * (harmonicReal i - harmonicReal j) := by
  have hI : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hJ : 0 < (j : ℝ) := by
    have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  let C : ℝ := 1 + 2 / (i : ℝ)
  have hlogStep (m : ℕ) (hjm : j ≤ m) :
      Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        C * (((m + 1 : ℕ) : ℝ))⁻¹ := by
    have hjmR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    have hM : 0 < (m : ℝ) := hJ.trans_le hjmR
    have hhalfM : (i : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < (m : ℝ) + 1) hM)
    have hnorm : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      field_simp [hM.ne']
      ring
    rw [hnorm] at hlog
    have hreciprocal : 1 / (m : ℝ) ≤ (1 + 2 / (i : ℝ)) / ((m : ℝ) + 1) := by
      apply (div_le_div_iff₀ hM (by positivity)).2
      have hh : (1 : ℝ) ≤ 2 * (m : ℝ) / (i : ℝ) :=
        (le_div_iff₀ hI).2 (by nlinarith only [hhalfM])
      have hid : (1 + 2 / (i : ℝ)) * (m : ℝ) =
          (m : ℝ) + 2 * (m : ℝ) / (i : ℝ) := by ring
      rw [hid]
      nlinarith only [hh]
    simpa only [C, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hlog.trans hreciprocal
  have hbound : ∀ m : ℕ, j ≤ m → Real.log ((m : ℝ) / (j : ℝ)) ≤
      C * (harmonicReal m - harmonicReal j) := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base => simp only [div_self hJ.ne', Real.log_one, sub_self, mul_zero, le_refl]
    | succ m hjm ih =>
        have hjmR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        have hM : 0 < (m : ℝ) := hJ.trans_le hjmR
        have hlogAdd : Real.log (((m + 1 : ℕ) : ℝ) / (j : ℝ)) =
            Real.log ((m : ℝ) / (j : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [Real.log_div (by positivity) hJ.ne', Real.log_div hM.ne' hJ.ne',
            Real.log_div (by positivity) hM.ne']
          ring
        have hH : harmonicReal (m + 1) = harmonicReal m + (((m + 1 : ℕ) : ℝ))⁻¹ := by
          simp [harmonicReal, harmonic_succ]
        have hh := hlogStep m hjm
        rw [hlogAdd, hH]
        nlinarith only [ih, hh]
  exact hbound i hji

/-- Exact derivative of the logarithmic part of the source OneMax potential;
sign and interval estimates remain separate obligations. -/
theorem hasDerivAt_sourceOneMaxPotential
    (N x : ℝ) (hN : 0 < N) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t))
      ((N - 16 * Real.sqrt x - 32) /
        (Real.sqrt x * (Real.sqrt x + 2) * (N + 16 * x + 32 * Real.sqrt x))) x := by
  let s : ℝ := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have hplus : 0 < s + 2 := by positivity
  have hdenPos : 0 < N + 16 * x + 32 * s := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt t) (1 / (2 * s)) x :=
    Real.hasDerivAt_sqrt hx.ne'
  have hlogFirst : HasDerivAt (fun t : ℝ => Real.log (Real.sqrt t + 2))
      ((1 / (2 * s)) / (s + 2)) x := (hsqrt.add_const 2).log hplus.ne'
  have hden : HasDerivAt (fun t : ℝ => N + 16 * t + 32 * Real.sqrt t)
      (16 + 32 * (1 / (2 * s))) x := by
    have hconst : HasDerivAt (fun _ : ℝ => N) (0 : ℝ) x := hasDerivAt_const x N
    have hlinear : HasDerivAt (fun t : ℝ => 16 * t) (16 : ℝ) x :=
      hasDerivAt_const_mul (x := x) (16 : ℝ)
    have hscaled : HasDerivAt (fun t : ℝ => 32 * Real.sqrt t)
        (32 * (1 / (2 * s))) x := HasDerivAt.const_mul (32 : ℝ) hsqrt
    have hsum : HasDerivAt (fun t : ℝ => N + 16 * t + 32 * Real.sqrt t)
        ((0 + 16) + 32 * (1 / (2 * s))) x := (hconst.add hlinear).add hscaled
    simpa only [zero_add] using hsum
  have hlogSecond : HasDerivAt (fun t : ℝ => Real.log (N + 16 * t + 32 * Real.sqrt t))
      ((16 + 32 * (1 / (2 * s))) / (N + 16 * x + 32 * s)) x := hden.log hdenPos.ne'
  have hraw : HasDerivAt (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t))
      (2 * ((1 / (2 * s)) / (s + 2)) -
        (16 + 32 * (1 / (2 * s))) / (N + 16 * x + 32 * s)) x :=
    (HasDerivAt.const_mul (2 : ℝ) hlogFirst).sub hlogSecond
  have halgebra : 2 * ((1 / (2 * s)) / (s + 2)) -
      (16 + 32 * (1 / (2 * s))) / (N + 16 * x + 32 * s) =
      (N - 16 * s - 32) / (s * (s + 2) * (N + 16 * x + 32 * s)) := by
    rw [← hs2]
    have hdenSquare : N + 16 * s ^ 2 + 32 * s ≠ 0 := by positivity
    field_simp [hs.ne', hplus.ne', hdenSquare]
    ring
  rw [halgebra] at hraw
  exact hraw


private theorem sourceOneMaxPotential_slopeEnvelope
    (N I x : ℝ) (hN : 256 ≤ N) (hI : 2 ≤ I) (hIcap : I ≤ N / 3 + 1)
    (hhalf : I / 2 ≤ x) (hxI : x ≤ I) :
    0 ≤ deriv (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)) x ∧
    x * deriv (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)) x ≤
      (Real.sqrt I / (Real.sqrt I + 2)) / (1 + 8 * I / N) := by
  have hNpos : 0 < N := by linarith
  have hIpos : 0 < I := by linarith
  have hx : 0 < x := by linarith
  let s : ℝ := Real.sqrt x
  let t : ℝ := Real.sqrt I
  let D : ℝ := N + 16 * x + 32 * s
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have ht : 0 < t := Real.sqrt_pos.mpr hIpos
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have hsp : 0 < s + 2 := by positivity
  have htp : 0 < t + 2 := by positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hxhalf : x ≤ N / 2 := by linarith
  have hmargin : 0 ≤ N * (N - 256) := mul_nonneg hNpos.le (by linarith)
  have hsq : (16 * s) ^ 2 ≤ (N - 32) ^ 2 := by nlinarith only [hs2, hmargin, hxhalf, hN]
  have hroot : 16 * s ≤ N - 32 := (sq_le_sq₀ (by positivity) (by linarith)).mp hsq
  have hnum : 0 ≤ N - 16 * s - 32 := by linarith
  have hd := (hasDerivAt_sourceOneMaxPotential N x hNpos hx).deriv
  rw [hd]
  change 0 ≤ (N - 16 * s - 32) / (s * (s + 2) * D) ∧
    x * ((N - 16 * s - 32) / (s * (s + 2) * D)) ≤ (t / (t + 2)) / (1 + 8 * I / N)
  refine ⟨div_nonneg hnum (by positivity), ?_⟩
  have hfactor : x * ((N - 16 * s - 32) / (s * (s + 2) * D)) =
      (s / (s + 2)) * ((N - 16 * s - 32) / D) := by
    rw [← hs2]
    field_simp [hs.ne', hsp.ne', hD.ne']
  have hst : s ≤ t := Real.sqrt_le_sqrt hxI
  have hfirst : s / (s + 2) ≤ t / (t + 2) := by
    apply (div_le_div_iff₀ hsp htp).2
    nlinarith only [hst]
  have hN8 : 0 < N + 8 * I := by positivity
  have hdenLower : N + 8 * I ≤ D := by dsimp only [D]; linarith [hs.le]
  have hnumUpper : N - 16 * s - 32 ≤ N := by linarith [hs.le]
  have hsecond : (N - 16 * s - 32) / D ≤ N / (N + 8 * I) := by
    apply (div_le_div_iff₀ hD hN8).2
    exact (mul_le_mul_of_nonneg_right hnumUpper hN8.le).trans
      (mul_le_mul_of_nonneg_left hdenLower hNpos.le)
  have hdenEq : (N + 8 * I) / N = 1 + 8 * I / N := by rw [add_div, div_self hNpos.ne']
  have hrate : N / (N + 8 * I) = (1 + 8 * I / N)⁻¹ := by rw [← hdenEq, inv_div]
  calc
    _ = (s / (s + 2)) * ((N - 16 * s - 32) / D) := hfactor
    _ ≤ (t / (t + 2)) * (N / (N + 8 * I)) :=
      mul_le_mul hfirst hsecond (div_nonneg hnum hD.le) (div_nonneg ht.le htp.le)
    _ = _ := by simp only [hrate, div_eq_mul_inv]

/-- Exact source logarithmic potential decrement on a genuine good-jump
band, including the necessary integer-lattice correction and no drift premise. -/
theorem sourceOneMaxPotential_goodJump_le
    (N : ℝ) (i j : ℕ) (hN : 256 ≤ N) (hi : 2 ≤ i)
    (hicap : (i : ℝ) ≤ N / 3 + 1) (hhalf : (i : ℝ) / 2 ≤ (j : ℝ)) (hji : j ≤ i) :
    (2 * Real.log (Real.sqrt (i : ℝ) + 2) - Real.log (N + 16 * (i : ℝ) + 32 * Real.sqrt (i : ℝ))) -
      (2 * Real.log (Real.sqrt (j : ℝ) + 2) - Real.log (N + 16 * (j : ℝ) + 32 * Real.sqrt (j : ℝ))) ≤
    ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)) *
      (1 + 2 / (i : ℝ)) * (harmonicReal i - harmonicReal j) := by
  let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) - Real.log (N + 16 * t + 32 * Real.sqrt t)
  let C : ℝ := (Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)
  let G : ℝ → ℝ := fun x => C * Real.log x - F x
  have hNpos : 0 < N := by linarith only [hN]
  have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hjpos : 0 < (j : ℝ) := by linarith only [hiR, hhalf]
  have hiPos : 0 < (i : ℝ) := by linarith only [hiR]
  have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hder (x : ℝ) (hx : x ∈ Set.Icc (j : ℝ) (i : ℝ)) :
      HasDerivAt G (C / x - deriv F x) x := by
    have hxp : 0 < x := hjpos.trans_le hx.1
    have hf : HasDerivAt F (deriv F x) x :=
      (hasDerivAt_sourceOneMaxPotential N x hNpos hxp).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => C * Real.log t) (C * x⁻¹) x :=
      HasDerivAt.const_mul C (Real.hasDerivAt_log hxp.ne')
    have hg : HasDerivAt G (C * x⁻¹ - deriv F x) x := hl.sub hf
    simpa only [div_eq_mul_inv] using hg
  have hcont : ContinuousOn G (Set.Icc (j : ℝ) (i : ℝ)) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (interior (Set.Icc (j : ℝ) (i : ℝ))) :=
    fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn G (Set.Icc (j : ℝ) (i : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff (by
      intro x hx
      have hxc := interior_subset hx
      have hxp : 0 < x := hjpos.trans_le hxc.1
      rw [(hder x hxc).deriv]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hxp).2
      have hb := (sourceOneMaxPotential_slopeEnvelope N (i : ℝ) x hN hiR hicap
        (hhalf.trans hxc.1) hxc.2).2
      simpa only [F, C, mul_comm] using hb)
  have hm := hmono (show (j : ℝ) ∈ Set.Icc (j : ℝ) (i : ℝ) from ⟨le_rfl, hjiR⟩)
    (show (i : ℝ) ∈ Set.Icc (j : ℝ) (i : ℝ) from ⟨hjiR, le_rfl⟩) hjiR
  have hlog : F (i : ℝ) - F (j : ℝ) ≤ C * Real.log ((i : ℝ) / (j : ℝ)) := by
    rw [Real.log_div hiPos.ne' hjpos.ne']
    dsimp only [G] at hm
    nlinarith only [hm]
  calc
    _ ≤ C * Real.log ((i : ℝ) / (j : ℝ)) := hlog
    _ ≤ C * ((1 + 2 / (i : ℝ)) * (harmonicReal i - harmonicReal j)) :=
      mul_le_mul_of_nonneg_left (log_div_le_half_scaled_harmonicGap i j hi hhalf hji) hC
    _ = _ := by ring


private theorem sourceOneMaxPotential_globalSlope
    (N x : ℝ) (hN : 256 ≤ N) (hx : 1 ≤ x) (hxcap : x ≤ N / 3 + 1) :
    0 ≤ deriv (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)) x ∧
    deriv (fun t : ℝ => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)) x ≤ 1 / x := by
  let I : ℝ := max 2 x
  have hNp : 0 < N := by linarith only [hN]
  have hxp : 0 < x := by linarith only [hx]
  have hI : 2 ≤ I := le_max_left _ _
  have hIcap : I ≤ N / 3 + 1 := max_le (by linarith only [hN]) hxcap
  have hhalf : I / 2 ≤ x := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact max_le (by linarith only [hx]) (by linarith only [hx])
  have hb := sourceOneMaxPotential_slopeEnvelope N I x hN hI hIcap hhalf (le_max_right _ _)
  have hroot : 0 < Real.sqrt I + 2 := by positivity
  have hbase : Real.sqrt I / (Real.sqrt I + 2) ≤ 1 :=
    (div_le_one hroot).2 (by linarith)
  have hIp : 0 ≤ I := by linarith only [hI]
  have hden : (1 : ℝ) ≤ 1 + 8 * I / N := by
    have hh : 0 ≤ 8 * I / N := by positivity
    linarith only [hh]
  have hcoef : (Real.sqrt I / (Real.sqrt I + 2)) / (1 + 8 * I / N) ≤ 1 :=
    (div_le_one (by linarith : 0 < 1 + 8 * I / N)).2 (hbase.trans hden)
  refine ⟨hb.1, (le_div_iff₀ hxp).2 ?_⟩
  simpa only [mul_comm] using hb.2.trans hcoef

private theorem sourceOneMaxPotential_globalDecrement
    (N u v : ℝ) (hN : 256 ≤ N) (hv : 1 ≤ v) (hvu : v ≤ u) (hucap : u ≤ N / 3 + 1) :
    let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) -
      Real.log (N + 16 * x + 32 * Real.sqrt x)
    0 ≤ F u - F v ∧ F u - F v ≤ Real.log (u / v) := by
  let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) - Real.log (N + 16 * x + 32 * Real.sqrt x)
  let G : ℝ → ℝ := fun x => Real.log x - F x
  have hNp : 0 < N := by linarith only [hN]
  have hvp : 0 < v := by linarith only [hv]
  have hup : 0 < u := hvp.trans_le hvu
  have hF (x : ℝ) (hx : x ∈ Set.Icc v u) : HasDerivAt F (deriv F x) x :=
    (hasDerivAt_sourceOneMaxPotential N x hNp (hvp.trans_le hx.1)).differentiableAt.hasDerivAt
  have hG (x : ℝ) (hx : x ∈ Set.Icc v u) : HasDerivAt G (x⁻¹ - deriv F x) x :=
    (Real.hasDerivAt_log (ne_of_gt (hvp.trans_le hx.1))).sub (hF x hx)
  have hFm : MonotoneOn F (Set.Icc v u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (by intro x hx; exact (sourceOneMaxPotential_globalSlope N x hN
          (hv.trans (interior_subset hx).1) ((interior_subset hx).2.trans hucap)).1)
  have hGm : MonotoneOn G (Set.Icc v u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (by
        intro x hx
        have hxc := interior_subset hx
        rw [(hG x hxc).deriv]
        have hb := (sourceOneMaxPotential_globalSlope N x hN (hv.trans hxc.1) (hxc.2.trans hucap)).2
        simpa only [one_div] using sub_nonneg.mpr hb)
  have hf := hFm (show v ∈ Set.Icc v u from ⟨le_rfl, hvu⟩)
    (show u ∈ Set.Icc v u from ⟨hvu, le_rfl⟩) hvu
  have hg := hGm (show v ∈ Set.Icc v u from ⟨le_rfl, hvu⟩)
    (show u ∈ Set.Icc v u from ⟨hvu, le_rfl⟩) hvu
  refine ⟨sub_nonneg.mpr hf, ?_⟩
  rw [Real.log_div hup.ne' hvp.ne']
  dsimp only [G] at hg
  linarith only [hg]

/-- The source-centered clipped potential is nonnegative, vanishes at the
target, and every monotone count jump loses at most its parent count. -/
theorem sourceOneMax_clippedPotential_bounds
    (N r : ℝ) (hN : 256 ≤ N) (hr : 1 ≤ r) (hrcap : r ≤ N / 3) :
    let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) -
      Real.log (N + 16 * x + 32 * Real.sqrt x)
    let V : ℕ → ℝ := fun i => F (max r (min (N / 3) (i : ℝ))) - F r
    (∀ i : ℕ, 0 ≤ V i) ∧ (∀ i : ℕ, (i : ℝ) ≤ r → V i = 0) ∧
      ∀ i j : ℕ, j ≤ i → 0 ≤ V i - V j ∧ V i - V j ≤ (i : ℝ) := by
  let F : ℝ → ℝ := fun x => 2 * Real.log (Real.sqrt x + 2) - Real.log (N + 16 * x + 32 * Real.sqrt x)
  let c : ℕ → ℝ := fun i => max r (min (N / 3) (i : ℝ))
  let V : ℕ → ℝ := fun i => F (c i) - F r
  have hcr (i : ℕ) : r ≤ c i := le_max_left _ _
  have hccap (i : ℕ) : c i ≤ N / 3 := max_le hrcap (min_le_left _ _)
  have hcmono {i j : ℕ} (hji : j ≤ i) : c j ≤ c i :=
    max_le_max le_rfl (min_le_min le_rfl (by exact_mod_cast hji))
  have hzero (i : ℕ) (hi : (i : ℝ) ≤ r) : V i = 0 := by
    have hc : c i = r := max_eq_left ((min_le_right _ _).trans hi)
    dsimp only [V]
    rw [hc, sub_self]
  refine ⟨?_, hzero, ?_⟩
  · intro i
    exact (sourceOneMaxPotential_globalDecrement N (c i) r hN hr (hcr i)
      ((hccap i).trans (by linarith))).1
  · intro i j hji
    have hd := sourceOneMaxPotential_globalDecrement N (c i) (c j) hN
      (hr.trans (hcr j)) (hcmono hji) ((hccap i).trans (by linarith))
    have he : V i - V j = F (c i) - F (c j) := by dsimp only [V]; ring
    rw [he]
    refine ⟨hd.1, ?_⟩
    by_cases hi : (i : ℝ) ≤ r
    · have hj : (j : ℝ) ≤ r := (by exact_mod_cast hji : (j : ℝ) ≤ (i : ℝ)).trans hi
      have hdiff : V i - V j = 0 := by rw [hzero i hi, hzero j hj, sub_self]
      rw [← he, hdiff]
      exact Nat.cast_nonneg i
    · have hci : c i ≤ (i : ℝ) := max_le (le_of_not_ge hi) (min_le_right _ _)
      have hcj1 : 1 ≤ c j := hr.trans (hcr j)
      have hcip : 0 < c i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hr.trans (hcr i))
      have hcjp : 0 < c j := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hcj1
      have hl := Real.log_le_sub_one_of_pos (div_pos hcip hcjp)
      have hfrac : c i / c j ≤ c i := (div_le_iff₀ hcjp).2 (by
        have hh := mul_le_mul_of_nonneg_left hcj1 hcip.le
        simpa only [mul_one] using hh)
      linarith only [hd.2, hl, hfrac, hci]


/-- Actual local expected decrement of the source-clipped potential, with the
full harmonic correction and a certified exceptional-event error. -/
theorem minOneMax_expectedClippedPotentialProgress_le {n : ℕ}
    (x : BitString n) (r : ℝ) (hn : 256 ≤ n) (hr : 1 ≤ r)
    (hrcap : r ≤ (n : ℝ) / 3) (hri : r < (oneCount x : ℝ))
    (hicap : (oneCount x : ℝ) ≤ (n : ℝ) / 3 + 1) :
    let i := oneCount x
    let N : ℝ := n
    let p : ℝ := 1 / N
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max r (min (N / 3) (j : ℝ))) - F r
    (∑ y : BitString n, onePlusOneTransition p
      (fun z : BitString n => -(oneCount z : ℝ)) x y * (V i - V (oneCount y))) ≤
      ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)) *
        (1 + 2 / (i : ℝ)) *
        (p * (1 - p) ^ (n - 1) *
          (1 + p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i) + 9 / N ^ 2 := by
  classical
  let i := oneCount x
  let N : ℝ := n
  let p : ℝ := 1 / N
  let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
    Real.log (N + 16 * t + 32 * Real.sqrt t)
  let c : ℕ → ℝ := fun j => max r (min (N / 3) (j : ℝ))
  let V : ℕ → ℝ := fun j => F (c j) - F r
  let C : ℝ := ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) /
    (1 + 8 * (i : ℝ) / N)) * (1 + 2 / (i : ℝ))
  let fitness : BitString n → ℝ := fun z => -(oneCount z : ℝ)
  let P : BitString n → ℝ := onePlusOneTransition p fitness x
  let H : BitString n → ℝ := fun y => harmonicReal i - harmonicReal (oneCount y)
  let B : BitString n → ℝ := fun y => if i / 2 < i - oneCount y then 1 else 0
  have hN : (256 : ℝ) ≤ N := by
    change (256 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p < 1 := by
    dsimp only [p]
    exact (div_lt_one hNp).2 (by linarith only [hN])
  have hi2 : 2 ≤ i := by
    have hiR : (1 : ℝ) < (i : ℝ) := lt_of_le_of_lt hr hri
    have : 1 < i := by exact_mod_cast hiR
    omega
  have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hhalf : 2 * i ≤ n := by
    have hh : 2 * (i : ℝ) ≤ (n : ℝ) := by dsimp only [N] at hN; linarith only [hicap, hN]
    exact_mod_cast hh
  have hbounds := sourceOneMax_clippedPotential_bounds N r hN hr hrcap
  have hgood (j : ℕ) (hji : j ≤ i) (hg : ¬ i / 2 < i - j) :
      V i - V j ≤ C * (harmonicReal i - harmonicReal j) := by
    by_cases hEq : j = i
    · simp only [hEq, sub_self, mul_zero, le_refl]
    have hjlt : j < i := lt_of_le_of_ne hji hEq
    have hjhalf : (i : ℝ) / 2 ≤ (j : ℝ) := by
      have hh : i ≤ 2 * j := by omega
      have hhR : (i : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hh
      linarith only [hhR]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      have hi2R : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      linarith only [hi2R, hjhalf]
    have hjcap : (j : ℝ) ≤ N / 3 := by
      have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hjlt
      linarith only [hh, hicap]
    have hci : c i ≤ (i : ℝ) := max_le hri.le (min_le_right _ _)
    have hcj : (j : ℝ) ≤ c j := by
      dsimp only [c]
      rw [min_eq_right hjcap]
      exact le_max_right _ _
    have hcri : 1 ≤ c i := hr.trans (le_max_left _ _)
    have hccap : c j ≤ N / 3 := max_le hrcap (min_le_left _ _)
    have hleft := (sourceOneMaxPotential_globalDecrement N (i : ℝ) (c i)
      hN hcri hci hicap).1
    have hright := (sourceOneMaxPotential_globalDecrement N (c j) (j : ℝ)
      hN hj1 hcj (hccap.trans (by linarith))).1
    have hscalar := sourceOneMaxPotential_goodJump_le N i j hN hi2 hicap hjhalf hji
    change F (i : ℝ) - F (j : ℝ) ≤ C * (harmonicReal i - harmonicReal j) at hscalar
    change 0 ≤ F (i : ℝ) - F (c i) at hleft
    change 0 ≤ F (c j) - F (j : ℝ) at hright
    dsimp only [V]
    linarith only [hscalar, hleft, hright]
  have hpush (g : BitString n → ℝ) :
      (∑ y : BitString n, P y * g y) = ∑ M : MutationMask n,
        mutationMaskWeight p M * g (selectedAfterMask fitness x M) := by
    exact pushforwardWeight_expectation (mutationMaskWeight p) (selectedAfterMask fitness x) g
  have hpoint (M : MutationMask n) :
      V i - V (oneCount (selectedAfterMask fitness x M)) ≤
        C * H (selectedAfterMask fitness x M) + (i : ℝ) * B (selectedAfterMask fitness x M) := by
    let j := oneCount (selectedAfterMask fitness x M)
    have hji : j ≤ i := by
      dsimp only [j, fitness, i]
      rw [minOneMax_selected_count]
      exact min_le_left _ _
    have hH : 0 ≤ H (selectedAfterMask fitness x M) := sub_nonneg.mpr (harmonicReal_mono hji)
    by_cases hb : i / 2 < i - j
    · have hB : B (selectedAfterMask fitness x M) = 1 := if_pos hb
      have hl : V i - V j ≤ (i : ℝ) := (hbounds.2.2 i j hji).2
      have hh : 0 ≤ C * H (selectedAfterMask fitness x M) := mul_nonneg hC hH
      rw [hB, mul_one]
      exact hl.trans (le_add_of_nonneg_left hh)
    · have hB : B (selectedAfterMask fitness x M) = 0 := if_neg hb
      rw [hB, mul_zero, add_zero]
      exact hgood j hji hb
  have hbridge : (∑ y : BitString n, P y * (V i - V (oneCount y))) ≤
      C * (∑ y : BitString n, P y * H y) + (i : ℝ) * (∑ y : BitString n, P y * B y) := by
    rw [hpush, hpush, hpush]
    calc
      _ ≤ ∑ M : MutationMask n, mutationMaskWeight p M *
          (C * H (selectedAfterMask fitness x M) + (i : ℝ) * B (selectedAfterMask fitness x M)) := by
        apply Finset.sum_le_sum
        intro M _
        exact mul_le_mul_of_nonneg_left (hpoint M) (mutationMaskWeight_nonneg hp0.le hp1.le M)
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro M _
        ring
  have hbad : (i : ℝ) * (∑ y : BitString n, P y * B y) ≤ 9 / N ^ 2 := by
    simpa only [P, B, fitness, i, N, p, mul_ite, mul_one, mul_zero] using
      minOneMax_weightedLargeJumpProbability_le x hi2 hhalf
  have hharm : (∑ y : BitString n, P y * H y) ≤
      p * (1 - p) ^ (n - 1) *
        (1 + p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i :=
    (minOneMax_expectedHarmonicProgress_le hp0 hp1 x).2
  exact hbridge.trans (add_le_add (mul_le_mul_of_nonneg_left hharm hC) hbad)


private theorem sourceOneMax_exp_unit_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + 2 * t := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
  have he := mul_le_mul_of_nonneg_left (Real.exp_one_lt_three.le) ht0
  nlinarith only [hc, he]

private theorem sourceOneMax_harmonicCorrection_le (n i : ℕ)
    (hn : 4096 ≤ n) (hi : 2 ≤ i) (hin : i ≤ n)
    (hicap : (i : ℝ) ≤ (n : ℝ) / 3 + 1) :
    let N : ℝ := n
    let p : ℝ := 1 / N
    (1 + p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i ≤
      1 + 8 * (i : ℝ) / N := by
  let N : ℝ := n
  let I : ℝ := i
  let p : ℝ := 1 / N
  let b : ℝ := p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2
  have hN : (4096 : ℝ) ≤ N := by change (4096 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hNm : 0 < N - 1 := by linarith only [hN]
  have hI : (2 : ℝ) ≤ I := by change (2 : ℝ) ≤ (i : ℝ); exact_mod_cast hi
  have hIp : 0 ≤ I := by linarith only [hI]
  have hcast : ((n - i : ℕ) : ℝ) = N - I := by exact Nat.cast_sub hin
  have hrate : p / (1 - p) = 1 / (N - 1) := by
    dsimp only [p]
    field_simp [hNp.ne', hNm.ne']
  have hb0 : 0 ≤ b := by dsimp only [b]; rw [hrate]; positivity
  have hbeq : b = (2 * N - 1 - I) / (N - 1) ^ 2 := by
    dsimp only [b]
    rw [hrate, hcast]
    field_simp [hNm.ne']
    ring
  have hb : b ≤ 5 / (2 * N) := by
    rw [hbeq]
    apply (div_le_div_iff₀ (sq_pos_of_pos hNm) (by positivity : 0 < 2 * N)).2
    have hpoly : 0 ≤ N ^ 2 - 8 * N + 5 := by
      have hh : 0 ≤ N * (N - 8) := mul_nonneg hNp.le (by linarith only [hN])
      nlinarith only [hh]
    have hNI : 0 ≤ N * I := mul_nonneg hNp.le hIp
    nlinarith only [hpoly, hNI]
  have hbI : I * b ≤ 95 / 96 := by
    have hh := mul_le_mul_of_nonneg_left hb hIp
    have hu : I * (5 / (2 * N)) ≤ (95 / 96 : ℝ) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2 * N)).2
      change (i : ℝ) ≤ (n : ℝ) / 3 + 1 at hicap
      change (4096 : ℝ) ≤ (n : ℝ) at hN
      dsimp only [I, N]
      linarith only [hicap, hN]
    exact hh.trans hu
  have hpow : (1 + b) ^ i ≤ Real.exp (I * b) := by
    have hh := pow_le_pow_left₀ (by linarith only [hb0] : 0 ≤ 1 + b)
      (by simpa only [add_comm] using Real.add_one_le_exp b) i
    simpa only [Real.exp_nat_mul, I] using hh
  have hexp := sourceOneMax_exp_unit_le (I * b) (mul_nonneg hIp hb0) (by linarith only [hbI])
  have hscale : 2 * (I * b) ≤ 5 * I / N := by
    calc
      _ = (2 * I) * b := by ring
      _ ≤ (2 * I) * (5 / (2 * N)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp [hNp.ne']
  have hlarger : 5 * I / N ≤ 8 * I / N :=
    div_le_div_of_nonneg_right (by nlinarith only [hIp]) hNp.le
  have hfin : (1 + b) ^ i ≤ 1 + 8 * I / N :=
    hpow.trans (hexp.trans (by linarith only [hscale, hlarger]))
  simpa only [b, add_assoc] using hfin

private theorem sourceOneMax_scalarDrift_le (n i : ℕ)
    (hn : 4096 ≤ n) (hi : 2 ≤ i) (hin : i ≤ n)
    (hicap : (i : ℝ) ≤ (n : ℝ) / 3 + 1) :
    let N : ℝ := n
    let p : ℝ := 1 / N
    ((Real.sqrt (i : ℝ) / (Real.sqrt (i : ℝ) + 2)) / (1 + 8 * (i : ℝ) / N)) *
      (1 + 2 / (i : ℝ)) *
      (p * (1 - p) ^ (n - 1) *
        (1 + p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i) + 9 / N ^ 2 ≤
      1 / (Real.exp 1 * N) := by
  let N : ℝ := n
  let I : ℝ := i
  let p : ℝ := 1 / N
  let q : ℝ := 1 - p
  let u := Real.sqrt I
  let v := Real.sqrt N
  let A : ℝ := (u / (u + 2)) * (1 + 2 / I)
  let D : ℝ := 1 + 8 * I / N
  let d : ℝ := 1 / (2 * (v + 2))
  let rate : ℝ := p * q ^ (n - 1)
  let power : ℝ := (1 + p / (1 - p) + ((n - i : ℕ) : ℝ) * (p / (1 - p)) ^ 2) ^ i
  have hN : (4096 : ℝ) ≤ N := by change (4096 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hI : (2 : ℝ) ≤ I := by change (2 : ℝ) ≤ (i : ℝ); exact_mod_cast hi
  have hIp : 0 < I := by linarith only [hI]
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p < 1 := by dsimp only [p]; exact (div_lt_one hNp).2 (by linarith only [hN])
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith only [hp1]
  have hrate0 : 0 ≤ rate := mul_nonneg hp0.le (pow_nonneg hq0 _)
  have hu : (4 / 3 : ℝ) ≤ u := Real.le_sqrt_of_sq_le (by nlinarith only [hI])
  have hup : 0 < u := by linarith only [hu]
  have hu2 : u ^ 2 = I := Real.sq_sqrt hIp.le
  have hv0 : 0 ≤ v := Real.sqrt_nonneg N
  have hv64 : (64 : ℝ) ≤ v := Real.le_sqrt_of_sq_le (by nlinarith only [hN])
  have hv2 : v ^ 2 = N := Real.sq_sqrt hNp.le
  have huv : u ≤ v := Real.sqrt_le_sqrt (by
    change (i : ℝ) ≤ (n : ℝ)
    exact_mod_cast hin)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hpow : power ≤ D := sourceOneMax_harmonicCorrection_le n i hn hi hin hicap
  have hAeq : A = (u ^ 2 + 2) / (u * (u + 2)) := by
    dsimp only [A]
    rw [← hu2]
    field_simp [hup.ne']
  have hmargin : A ≤ 1 - 1 / (2 * (u + 2)) := by
    rw [hAeq]
    have hright : 1 - 1 / (2 * (u + 2)) = (2 * u + 3) / (2 * (u + 2)) := by
      field_simp
      ring
    rw [hright]
    apply (div_le_div_iff₀ (by positivity : 0 < u * (u + 2)) (by positivity : 0 < 2 * (u + 2))).2
    have hh : 0 ≤ (u + 2) * (3 * u - 4) := mul_nonneg (by positivity) (by linarith only [hu])
    nlinarith only [hh]
  have hAm : A ≤ 1 - d := by
    have hh : d ≤ 1 / (2 * (u + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [huv]
    linarith only [hmargin, hh]
  have hAbs : 29 / N ≤ d := by
    have hNv : 58 * (v + 2) ≤ N := by
      have hh : 0 ≤ v * (v - 64) := mul_nonneg hv0 (by linarith only [hv64])
      nlinarith only [hh, hv2, hv64]
    apply (div_le_div_iff₀ hNp (by positivity : 0 < 2 * (v + 2))).2
    linarith only [hNv]
  have hsingle : Real.exp 1 * N * rate ≤ 1 + 2 / N := by
    have hqe : q ≤ Real.exp (-1 / N) := by
      have hh := Real.add_one_le_exp (-1 / N)
      dsimp only [q, p]
      simpa only [neg_div, neg_add_eq_sub] using hh
    have hpowq := pow_le_pow_left₀ hq0 hqe (n - 1)
    have he : Real.exp 1 * N * rate ≤ Real.exp (1 / N) := by
      calc
        _ = Real.exp 1 * q ^ (n - 1) := by dsimp only [rate, p]; field_simp [hNp.ne']
        _ ≤ Real.exp 1 * (Real.exp (-1 / N)) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpowq (Real.exp_pos 1).le
        _ = Real.exp (1 + ((n - 1 : ℕ) : ℝ) * (-1 / N)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ = Real.exp (1 / N) := by
          congr 1
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          change 1 + (N - 1) * (-1 / N) = 1 / N
          field_simp [hNp.ne']
          ring
    have ht0 : 0 ≤ 1 / N := by positivity
    have ht1 : 1 / N ≤ 1 := (div_le_one hNp).2 (by linarith only [hN])
    exact he.trans (by simpa only [mul_one_div] using sourceOneMax_exp_unit_le (1 / N) ht0 ht1)
  have hmain : (A / D) * (rate * power) ≤ A * rate := by
    calc
      _ = (A * rate / D) * power := by ring
      _ ≤ (A * rate / D) * D := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by field_simp [hD.ne']
  have hscaled : ((A / D) * (rate * power) + 9 / N ^ 2) * (Real.exp 1 * N) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hmain (mul_nonneg (Real.exp_pos 1).le hNp.le)
    have hAf := mul_le_mul_of_nonneg_left hsingle hA0
    have hAd := mul_le_mul_of_nonneg_right hAm (show 0 ≤ 1 + 2 / N by positivity)
    have he3 := Real.exp_one_lt_three
    have heN : 9 * Real.exp 1 / N ≤ 27 / N :=
      div_le_div_of_nonneg_right (by linarith only [he3]) hNp.le
    have herr : (9 / N ^ 2) * (Real.exp 1 * N) = 9 * Real.exp 1 / N := by
      field_simp [hNp.ne']
    have hdN : 0 ≤ d * (2 / N) := by positivity
    have hAf' : A * rate * (Real.exp 1 * N) ≤ A * (1 + 2 / N) := by
      calc
        _ = A * (Real.exp 1 * N * rate) := by ring
        _ ≤ _ := hAf
    have hAd' : A * (1 + 2 / N) ≤ 1 - d + 2 / N := by
      calc
        _ ≤ (1 - d) * (1 + 2 / N) := hAd
        _ = (1 - d + 2 / N) - d * (2 / N) := by ring
        _ ≤ _ := sub_le_self _ hdN
    rw [add_mul, herr]
    calc
      _ ≤ A * rate * (Real.exp 1 * N) + 9 * Real.exp 1 / N := add_le_add hh le_rfl
      _ ≤ A * (1 + 2 / N) + 9 * Real.exp 1 / N := add_le_add hAf' le_rfl
      _ ≤ (1 - d + 2 / N) + 27 / N := add_le_add hAd' heN
      _ = 1 - d + 29 / N := by ring
      _ ≤ 1 := by linarith only [hAbs]
  have hresult : (A / D) * (rate * power) + 9 / N ^ 2 ≤ 1 / (Real.exp 1 * N) :=
    (le_div_iff₀ (mul_pos (Real.exp_pos 1) hNp)).2 hscaled
  convert hresult using 1
  dsimp only [A, D, rate, power, q, u, I]
  ring

/-- The actual source-clipped local expected decrement is at most1/(e*n),
with the exceptional-event error absorbed at an explicit finite cutoff. -/
theorem minOneMax_expectedClippedPotentialProgress_le_sharp {n : ℕ}
    (x : BitString n) (r : ℝ) (hn : 4096 ≤ n) (hr : 1 ≤ r)
    (hrcap : r ≤ (n : ℝ) / 3) (hri : r < (oneCount x : ℝ))
    (hicap : (oneCount x : ℝ) ≤ (n : ℝ) / 3 + 1) :
    let N : ℝ := n
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max r (min (N / 3) (j : ℝ))) - F r
    (∑ y : BitString n, onePlusOneTransition (1 / N)
      (fun z : BitString n => -(oneCount z : ℝ)) x y *
        (V (oneCount x) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  have hi : 2 ≤ oneCount x := by
    have hh : (1 : ℝ) < (oneCount x : ℝ) := hr.trans_lt hri
    have : 1 < oneCount x := by exact_mod_cast hh
    omega
  exact (minOneMax_expectedClippedPotentialProgress_le x r (by omega) hr hrcap hri hicap).trans
    (sourceOneMax_scalarDrift_le n (oneCount x) hn hi (oneCount_le x) hicap)


/-- Global actual source-clipped drift: count-CDF order compares high parents
to an actual ceiling reference while retaining the real source cap. -/
theorem minOneMax_expectedClippedPotentialProgress_le_global {n : ℕ}
    (x : BitString n) (r : ℝ) (hn : 4096 ≤ n) (hr : 1 ≤ r)
    (hrcap : r ≤ (n : ℝ) / 3) :
    let N : ℝ := n
    let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
      Real.log (N + 16 * t + 32 * Real.sqrt t)
    let V : ℕ → ℝ := fun j => F (max r (min (N / 3) (j : ℝ))) - F r
    (∑ y : BitString n, onePlusOneTransition (1 / N)
      (fun z : BitString n => -(oneCount z : ℝ)) x y *
        (V (oneCount x) - V (oneCount y))) ≤ 1 / (Real.exp 1 * N) := by
  classical
  let N : ℝ := n
  let a : ℝ := N / 3
  let p : ℝ := 1 / N
  let F : ℝ → ℝ := fun t => 2 * Real.log (Real.sqrt t + 2) -
    Real.log (N + 16 * t + 32 * Real.sqrt t)
  let V : ℕ → ℝ := fun j => F (max r (min a (j : ℝ))) - F r
  let fitness : BitString n → ℝ := fun z => -(oneCount z : ℝ)
  let P := onePlusOneTransition p fitness
  change (∑ y : BitString n, P x y * (V (oneCount x) - V (oneCount y))) ≤
    1 / (Real.exp 1 * N)
  have hN : (4096 : ℝ) ≤ N := by change (4096 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith only [hN]
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hpHalf : p ≤ 1 / 2 := by
    dsimp only [p]
    apply (div_le_div_iff₀ hNp (by norm_num : (0 : ℝ) < 2)).2
    linarith only [hN]
  have hp1 : p ≤ 1 := hpHalf.trans (by norm_num)
  have hP : IsStochastic P := onePlusOneTransition_stochastic hp0 hp1 fitness
  have hrA : r ≤ a := hrcap
  have hbounds := sourceOneMax_clippedPotential_bounds N r
    (show 256 ≤ N by linarith only [hN]) hr hrcap
  have hVmono : Monotone V := by
    intro i j hij
    exact sub_nonneg.mp (hbounds.2.2 j i hij).1
  have hzero (hx : V (oneCount x) = 0) :
      (∑ y : BitString n, P x y * (V (oneCount x) - V (oneCount y))) ≤
        1 / (Real.exp 1 * N) := by
    have hh : (∑ y : BitString n, P x y * (V (oneCount x) - V (oneCount y))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro y _
      rw [hx, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hP.1 x y) (neg_nonpos.mpr (hbounds.1 _))
    exact hh.trans (by positivity)
  by_cases hEq : r = a
  · apply hzero
    have hmin : min a (oneCount x : ℝ) ≤ r := by rw [hEq]; exact min_le_left _ _
    dsimp only [V]
    rw [max_eq_left hmin, sub_self]
  by_cases htarget : (oneCount x : ℝ) ≤ r
  · exact hzero (hbounds.2.1 _ htarget)
  have hri : r < (oneCount x : ℝ) := lt_of_not_ge htarget
  have hra : r < a := lt_of_le_of_ne hrA hEq
  let m : ℕ := ⌈a⌉₊
  have hmLower : a ≤ (m : ℝ) := Nat.le_ceil a
  have hmUpper : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one (by dsimp only [a]; positivity)
  have hmLt : m < n := by
    have hh : (m : ℝ) < (n : ℝ) := by
      change (m : ℝ) < N
      dsimp only [a] at hmUpper
      linarith only [hmUpper, hN]
    exact_mod_cast hh
  let z : BitString n := fun j => decide (j.val < m)
  have hz : oneCount z = m := by
    calc
      _ = (Finset.Iio (⟨m, hmLt⟩ : Fin n)).card := by
        have he : (Finset.univ.filter (fun j : Fin n => j.val < m)) =
            Finset.Iio (⟨m, hmLt⟩ : Fin n) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        simpa only [oneCount, z, bitValue, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id] using
          congrArg Finset.card he
      _ = m := Fin.card_Iio _
  have hzcap : (oneCount z : ℝ) ≤ N / 3 + 1 := by rw [hz]; exact hmUpper.le
  have hzNonterm : r < (oneCount z : ℝ) := by rw [hz]; exact hra.trans_le hmLower
  by_cases hlocal : oneCount x ≤ m
  · have hicap : (oneCount x : ℝ) ≤ N / 3 + 1 := by
      have hh : (oneCount x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlocal
      exact hh.trans hmUpper.le
    exact minOneMax_expectedClippedPotentialProgress_le_sharp x r hn hr hrcap hri hicap
  have hmx : m ≤ oneCount x := by omega
  have hpush (u : BitString n) (G : BitString n → ℝ) :
      (∑ y : BitString n, P u y * G y) = ∑ M : MutationMask n,
        mutationMaskWeight p M * G (selectedAfterMask fitness u M) :=
    pushforwardWeight_expectation (mutationMaskWeight p) (selectedAfterMask fitness u) G
  have hflat (j : ℕ) (hj : a ≤ (j : ℝ)) : V j = F a - F r := by
    dsimp only [V]
    rw [min_eq_left hj, max_eq_right hrA]
  have hplateau (u : BitString n) (hu : a ≤ (oneCount u : ℝ)) :
      (∑ y : BitString n, P u y * (V (oneCount u) - V (oneCount y))) =
        F a - F r - ∑ M : MutationMask n,
          mutationMaskWeight p M * V (oneCount (mutateWithMask u M)) := by
    have hmin (j : ℕ) : V (min (oneCount u) j) = V j := by
      by_cases hji : j ≤ oneCount u
      · rw [min_eq_right hji]
      · have hij : oneCount u ≤ j := le_of_not_ge hji
        have hj : a ≤ (j : ℝ) := hu.trans (by exact_mod_cast hij)
        rw [min_eq_left hij, hflat _ hu, hflat _ hj]
    have hselected (M : MutationMask n) :
        oneCount (selectedAfterMask fitness u M) = min (oneCount u) (oneCount (mutateWithMask u M)) :=
      minOneMax_selected_count u M
    rw [hpush]
    simp_rw [hselected, hmin, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mutationMaskWeight_sum, one_mul, hflat _ hu]
  have hexpect :
      (∑ M : MutationMask n, mutationMaskWeight p M * V (oneCount (mutateWithMask z M))) ≤
        ∑ M : MutationMask n, mutationMaskWeight p M * V (oneCount (mutateWithMask x M)) := by
    apply finiteCount_expectation_mono_of_cdf (mutationMaskWeight p) (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask z M))
      (fun M : MutationMask n => oneCount (mutateWithMask x M)) n
      (mutationMaskWeight_sum n p) (mutationMaskWeight_sum n p)
      (fun M => oneCount_le _) (fun M => oneCount_le _) _ V hVmono
    intro j
    apply independentBitMutation_oneCount_cdf_antitone hp0 hpHalf z x _ j
    rw [hz]
    exact hmx
  have hRef := minOneMax_expectedClippedPotentialProgress_le_sharp z r hn hr hrcap hzNonterm hzcap
  change (∑ y : BitString n, P z y * (V (oneCount z) - V (oneCount y))) ≤
    1 / (Real.exp 1 * N) at hRef
  rw [hplateau z (by rw [hz]; exact hmLower)] at hRef
  rw [hplateau x (hmLower.trans (by exact_mod_cast hmx))]
  exact (sub_le_sub_left hexpect _).trans hRef

end ECRuntime
