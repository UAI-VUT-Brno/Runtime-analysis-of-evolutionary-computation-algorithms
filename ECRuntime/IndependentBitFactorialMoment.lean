import ECRuntime.StaticUnaryUnbiasedPairNormalization
import ECRuntime.IndependentBitExpectedMutationRadius
import Mathlib

open scoped BigOperators
namespace ECRuntime

/-! Exact independent-bit moments needed to discharge P10's corrected sharp
runtime certificate. See the paper roadmap for the mathematical development. -/

/-- The actual Bernoulli mask weights give mass `p^|S|` to masks containing
all prescribed coordinates; the remaining coordinates are unrestricted. -/
theorem independentBitMask_forcedFlipMass
    {n : ℕ} (p : ℝ) (forced : MutationMask n) :
    (∑ mask : MutationMask n,
      if forced ⊆ mask then mutationMaskWeight p mask else 0) =
      p ^ forced.card := by
  classical
  let g : Fin n → ℝ := fun i => if i ∈ forced then 0 else 1 - p
  have hexpand := Fintype.prod_add (fun _i : Fin n => p) g
  calc
    (∑ mask : MutationMask n,
      if forced ⊆ mask then mutationMaskWeight p mask else 0) =
        ∑ mask : MutationMask n,
          (∏ _i ∈ mask, p) * ∏ i ∈ maskᶜ, g i := by
      apply Finset.sum_congr rfl
      intro mask _
      by_cases hs : forced ⊆ mask
      · rw [if_pos hs]
        have hg : (∏ i ∈ maskᶜ, g i) = (1 - p) ^ (maskᶜ).card := by
          calc
            (∏ i ∈ maskᶜ, g i) = ∏ _i ∈ maskᶜ, (1 - p) := by
              apply Finset.prod_congr rfl
              intro i hi
              have hnot : i ∉ forced := by
                intro hif
                exact (Finset.mem_compl.mp hi) (hs hif)
              simp [g, hnot]
            _ = (1 - p) ^ (maskᶜ).card := by simp
        rw [hg]
        simp [mutationMaskWeight, Finset.card_compl]
      · rw [if_neg hs]
        obtain ⟨i, hif, him⟩ := Finset.not_subset.mp hs
        have hz : (∏ j ∈ maskᶜ, g j) = 0 :=
          Finset.prod_eq_zero (by simpa using him) (by simp [g, hif])
        rw [hz, mul_zero]
    _ = ∏ i : Fin n, (p + g i) := hexpand.symm
    _ = ∏ i : Fin n, if i ∈ forced then p else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ forced <;> simp [g, hi]
    _ = p ^ forced.card := by
      rw [Finset.prod_ite_mem_eq]
      simp

/-- Exact weight of prescribed flips and prescribed untouched coordinates. -/
private theorem independentBitMask_patternMass {n : ℕ} (p : ℝ)
    (R T : MutationMask n) (hRT : Disjoint R T) :
    (∑ M : MutationMask n,
      if R ⊆ M ∧ Disjoint T M then mutationMaskWeight p M else 0) =
      p ^ R.card * (1 - p) ^ T.card := by
  classical
  let f : Fin n → ℝ := fun i => if i ∈ T then 0 else p
  let g : Fin n → ℝ := fun i => if i ∈ R then 0 else 1 - p
  have hexpand := Fintype.prod_add f g
  calc
    (∑ M : MutationMask n,
      if R ⊆ M ∧ Disjoint T M then mutationMaskWeight p M else 0) =
        ∑ M : MutationMask n, (∏ i ∈ M, f i) * ∏ i ∈ Mᶜ, g i := by
      apply Finset.sum_congr rfl
      intro M _
      by_cases hgood : R ⊆ M ∧ Disjoint T M
      · rw [if_pos hgood]
        have hf : (∏ i ∈ M, f i) = p ^ M.card := by
          calc
            _ = ∏ _i ∈ M, p := by
              apply Finset.prod_congr rfl
              intro i hi
              have hit : i ∉ T := fun ht => (Finset.disjoint_left.mp hgood.2 ht) hi
              simp [f, hit]
            _ = _ := by simp
        have hg : (∏ i ∈ Mᶜ, g i) = (1 - p) ^ (Mᶜ).card := by
          calc
            _ = ∏ _i ∈ Mᶜ, (1 - p) := by
              apply Finset.prod_congr rfl
              intro i hi
              have hir : i ∉ R := fun hr => (Finset.mem_compl.mp hi) (hgood.1 hr)
              simp [g, hir]
            _ = _ := by simp
        rw [hf, hg]
        simp [mutationMaskWeight, Finset.card_compl]
      · rw [if_neg hgood]
        by_cases hR : R ⊆ M
        · have hT : ¬ Disjoint T M := fun ht => hgood ⟨hR, ht⟩
          obtain ⟨i, hiT, hiM⟩ := Finset.not_disjoint_iff.mp hT
          have hz : (∏ j ∈ M, f j) = 0 :=
            Finset.prod_eq_zero hiM (by simp [f, hiT])
          rw [hz, zero_mul]
        · obtain ⟨i, hiR, hiM⟩ := Finset.not_subset.mp hR
          have hz : (∏ j ∈ Mᶜ, g j) = 0 :=
            Finset.prod_eq_zero (by simpa using hiM) (by simp [g, hiR])
          rw [hz, mul_zero]
    _ = ∏ i : Fin n, (f i + g i) := hexpand.symm
    _ = ∏ i : Fin n,
        (if i ∈ R then p else 1) * (if i ∈ T then 1 - p else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hiR : i ∈ R
      · have hiT : i ∉ T := Finset.disjoint_left.mp hRT hiR
        simp [f, g, hiR, hiT]
      · by_cases hiT : i ∈ T <;> simp [f, g, hiR, hiT]
    _ = p ^ R.card * (1 - p) ^ T.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
      simp

/-- Subsets of a block that lie in a mask are subsets of its intersection. -/
private theorem powersetCard_filter_subset {n : ℕ}
    (S M : MutationMask n) (r : ℕ) :
    (S.powersetCard r).filter (fun U => U ⊆ M) = (S ∩ M).powersetCard r := by
  classical
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hUS, hr⟩, hUM⟩
    exact ⟨fun i hi => Finset.mem_inter.mpr ⟨hUS hi, hUM hi⟩, hr⟩
  · rintro ⟨hU, hr⟩
    exact ⟨⟨fun i hi => (Finset.mem_inter.mp (hU hi)).1, hr⟩,
      fun i hi => (Finset.mem_inter.mp (hU hi)).2⟩

/-- Actual independent-bit mixed subset moment on three disjoint coordinate
blocks. The exact mask identity supplies the independence needed for P10's
one-step lower-bound drift calculation, rather than assuming a product law. -/
theorem independentBitMask_mixedSubsetMoment {n : ℕ}
    (p : ℝ) (S R T : MutationMask n)
    (hSR : Disjoint S R) (hST : Disjoint S T) (hRT : Disjoint R T) (r : ℕ) :
    (∑ M : MutationMask n,
      if R ⊆ M ∧ Disjoint T M then
        mutationMaskWeight p M * (Nat.choose (S ∩ M).card r : ℝ) else 0) =
      (Nat.choose S.card r : ℝ) * p ^ R.card * p ^ r * (1 - p) ^ T.card := by
  classical
  have hcount (M : MutationMask n) :
      (∑ U ∈ S.powersetCard r, if U ⊆ M then mutationMaskWeight p M else 0) =
        (Nat.choose (S ∩ M).card r : ℝ) * mutationMaskWeight p M := by
    rw [← Finset.sum_filter, powersetCard_filter_subset]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  calc
    (∑ M : MutationMask n,
      if R ⊆ M ∧ Disjoint T M then
        mutationMaskWeight p M * (Nat.choose (S ∩ M).card r : ℝ) else 0) =
        ∑ M : MutationMask n, ∑ U ∈ S.powersetCard r,
          if (R ⊆ M ∧ Disjoint T M) ∧ U ⊆ M then mutationMaskWeight p M else 0 := by
      apply Finset.sum_congr rfl
      intro M _
      by_cases hg : R ⊆ M ∧ Disjoint T M
      · simpa only [hg, true_and, if_true, mul_comm] using (hcount M).symm
      · simp [hg]
    _ = ∑ U ∈ S.powersetCard r, ∑ M : MutationMask n,
          if (R ⊆ M ∧ Disjoint T M) ∧ U ⊆ M then mutationMaskWeight p M else 0 :=
      Finset.sum_comm
    _ = ∑ U ∈ S.powersetCard r, p ^ (R.card + r) * (1 - p) ^ T.card := by
      apply Finset.sum_congr rfl
      intro U hU
      obtain ⟨hUS, hUr⟩ := Finset.mem_powersetCard.mp hU
      have hRU : Disjoint R U := by
        apply Finset.disjoint_left.mpr
        intro i hiR hiU
        exact (Finset.disjoint_left.mp hSR (hUS hiU)) hiR
      have hRUT : Disjoint (R ∪ U) T := by
        apply Finset.disjoint_left.mpr
        intro i hi hiT
        rcases Finset.mem_union.mp hi with hiR | hiU
        · exact (Finset.disjoint_left.mp hRT hiR) hiT
        · exact (Finset.disjoint_left.mp hST (hUS hiU)) hiT
      have hevent (M : MutationMask n) :
          ((R ⊆ M ∧ Disjoint T M) ∧ U ⊆ M) ↔
            ((R ∪ U) ⊆ M ∧ Disjoint T M) := by
        simp only [Finset.union_subset_iff]
        tauto
      simp_rw [hevent]
      rw [independentBitMask_patternMass p (R ∪ U) T hRUT,
        Finset.card_union_of_disjoint hRU, hUr]
    _ = (Nat.choose S.card r : ℝ) * p ^ R.card * p ^ r * (1 - p) ^ T.card := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, pow_add]
      ring

namespace StaticUnaryUnbiasedMutation

/-- Two distinct prescribed coordinates of independent bit mutation flip
with probability `p²`, derived from the actual mask distribution. -/
theorem independentBitLaw_pairFlipMass
    {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Fin n) (hij : i ≠ j) :
    (independentBitLaw (n := n) p hp0 hp1).pairFlipMass i j = p ^ 2 := by
  change (∑ mask : MutationMask n,
    if i ∈ mask ∧ j ∈ mask then mutationMaskWeight p mask else 0) = p ^ 2
  simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.card_pair hij] using
    independentBitMask_forcedFlipMass p ({i, j} : MutationMask n)

/-- The exact second factorial moment of independent-bit mutation,
including dimensions zero and one. -/
theorem independentBitLaw_secondFactorialRadiusMoment
    (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (independentBitLaw (n := n) p hp0 hp1).secondFactorialRadiusMoment =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p ^ 2 := by
  classical
  let law : StaticUnaryUnbiasedMutation n := independentBitLaw p hp0 hp1
  change law.secondFactorialRadiusMoment = _
  calc
    law.secondFactorialRadiusMoment =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, law.pairFlipMass i j :=
      law.orderedDistinctPairMass_eq_secondFactorialRadiusMoment.symm
    _ = ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, p ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      exact independentBitLaw_pairFlipMass p hp0 hp1 i j
        (Ne.symm (Finset.mem_erase.mp hj).1)
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end StaticUnaryUnbiasedMutation
end ECRuntime
