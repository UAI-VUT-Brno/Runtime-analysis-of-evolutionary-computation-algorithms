import ECRuntime.Transition
import Mathlib

open scoped BigOperators
namespace ECRuntime

/-! P10, journal Lemma 6.1. The actual finite Bernoulli mask law is used directly.
Private symmetry and adjacent-parent identities discharge the algorithm facts;
no conditional stochastic-kernel assumption appears in the public theorem. -/

/-- Partition all masks into pairs differing only at one fixed coordinate. -/
private theorem maskSum_split_coordinate {n : ℕ} (i : Fin n)
    (f : MutationMask n → ℝ) :
    (∑ M : MutationMask n, f M) =
      ∑ M ∈ ((Finset.univ : Finset (Fin n)).erase i).powerset,
        (f M + f (insert i M)) := by
  classical
  have h := Finset.sum_powerset_insert
    (s := (Finset.univ : Finset (Fin n)).erase i) (a := i) (by simp) f
  simpa only [Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ,
    Finset.sum_add_distrib] using h

/-- Reindexing coordinates preserves the actual offspring-count distribution. -/
private theorem mutationCDF_coordinate_reindex {n : ℕ} (p : ℝ)
    (a b : BitString n) (σ : Equiv.Perm (Fin n))
    (hab : ∀ i, a i = b (σ i)) (j : ℕ) :
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask a M) ≤ j) =
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask b M) ≤ j) := by
  classical
  have hcount (M : MutationMask n) :
      oneCount (mutateWithMask a M) =
        oneCount (mutateWithMask b (σ.finsetCongr M)) := by
    unfold oneCount
    refine Fintype.sum_equiv σ
      (fun i => bitValue (mutateWithMask a M i))
      (fun i => bitValue (mutateWithMask b (σ.finsetCongr M) i)) ?_
    intro i
    have hm : σ i ∈ σ.finsetCongr M ↔ i ∈ M := by simp
    simp only [mutateWithMask, hm, hab i]
  simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
  refine Fintype.sum_equiv σ.finsetCongr
    (fun M : MutationMask n =>
      if oneCount (mutateWithMask a M) ≤ j then mutationMaskWeight p M else 0)
    (fun M : MutationMask n =>
      if oneCount (mutateWithMask b M) ≤ j then mutationMaskWeight p M else 0) ?_
  intro M
  have hw : mutationMaskWeight p M = mutationMaskWeight p (σ.finsetCongr M) := by
    simp [mutationMaskWeight]
  rw [← hcount M, ← hw]

/-- Parents with the same number of ones have the same offspring-count law. -/
private theorem mutationCDF_equal_count {n : ℕ} (p : ℝ)
    (a b : BitString n) (hab : oneCount a = oneCount b) (j : ℕ) :
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask a M) ≤ j) =
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask b M) ≤ j) := by
  classical
  have hz : zeroCount a = zeroCount b := by
    have ha := oneCount_add_zeroCount a
    have hb := oneCount_add_zeroCount b
    omega
  let s := zeroPositions a
  let t := zeroPositions b
  have hcard : s.card = t.card := by
    dsimp [s, t]
    rw [zeroPositions_card, zeroPositions_card, hz]
  let e : s ≃ t := Finset.equivOfCardEq hcard
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have hzero (i : Fin n) : a i = false ↔ b (σ i) = false := by
    constructor
    · intro hai
      have hsi : i ∈ s := by simpa only [s, mem_zeroPositions] using hai
      have hti := e.extendSubtype_mem i hsi
      simpa only [t, σ, mem_zeroPositions] using hti
    · intro hbi
      by_contra hai
      have hsi : i ∉ s := by simpa only [s, mem_zeroPositions] using hai
      have hti := e.extendSubtype_not_mem i hsi
      apply hti
      simpa only [t, σ, mem_zeroPositions] using hbi
  have hbits : ∀ i, a i = b (σ i) := by
    intro i
    have h := hzero i
    cases hai : a i <;> cases hbi : b (σ i) <;> simp_all
  exact mutationCDF_coordinate_reindex p a b σ hbits j

/-- Changing a parent zero to one cannot increase its lower offspring-count CDF
when `p≤1/2`. Paired masks exchange the offspring and order their weights. -/
private theorem mutationCDF_adjacent {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (a : BitString n) (i : Fin n) (hai : a i = false) (j : ℕ) :
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n =>
        oneCount (mutateWithMask (mutateWithMask a {i}) M) ≤ j) ≤
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask a M) ≤ j) := by
  classical
  let b := mutateWithMask a {i}
  change finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask b M) ≤ j) ≤
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask a M) ≤ j)
  simp only [finiteEventMass, Set.indicator_apply, Set.mem_setOf_eq]
  rw [maskSum_split_coordinate i, maskSum_split_coordinate i]
  apply Finset.sum_le_sum
  intro M hM
  have hsub : M ⊆ (Finset.univ : Finset (Fin n)).erase i := Finset.mem_powerset.mp hM
  have hiM : i ∉ M := by
    intro hi
    exact (Finset.mem_erase.mp (hsub hi)).1 rfl
  have hswap₁ : mutateWithMask a (insert i M) = mutateWithMask b M := by
    funext z
    by_cases hzi : z = i
    · subst z
      simp [b, mutateWithMask, hiM]
    · simp [b, mutateWithMask, hzi]
  have hswap₂ : mutateWithMask b (insert i M) = mutateWithMask a M := by
    funext z
    by_cases hzi : z = i
    · subst z
      simp [b, mutateWithMask, hiM]
    · simp [b, mutateWithMask, hzi]
  have hcount : oneCount (mutateWithMask b M) = oneCount (mutateWithMask a M) + 1 := by
    have hiu : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hrest :
        (∑ z ∈ (Finset.univ : Finset (Fin n)).erase i,
          bitValue (mutateWithMask b M z)) =
        ∑ z ∈ (Finset.univ : Finset (Fin n)).erase i,
          bitValue (mutateWithMask a M z) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      simp [b, mutateWithMask, hzi]
    unfold oneCount
    rw [← Finset.sum_erase_add Finset.univ
      (fun z => bitValue (mutateWithMask b M z)) hiu]
    rw [← Finset.sum_erase_add Finset.univ
      (fun z => bitValue (mutateWithMask a M z)) hiu]
    rw [hrest]
    simp [b, mutateWithMask, hiM, hai]
  have hbalance : (1 - p) * mutationMaskWeight p (insert i M) =
      p * mutationMaskWeight p M := by
    simpa [hiM] using
      mutationMaskWeight_erase_balance p (insert i M) i (by simp)
  have hq : 0 < 1 - p := by linarith
  have hpq : p ≤ 1 - p := by linarith
  have hscaled : (1 - p) * mutationMaskWeight p (insert i M) ≤
      (1 - p) * mutationMaskWeight p M := by
    rw [hbalance]
    exact mul_le_mul_of_nonneg_right hpq
      (mutationMaskWeight_nonneg hp0 (by linarith) M)
  have hweight : mutationMaskWeight p (insert i M) ≤ mutationMaskWeight p M :=
    (mul_le_mul_iff_of_pos_left hq).1 hscaled
  change
    (if oneCount (mutateWithMask b M) ≤ j then mutationMaskWeight p M else 0) +
      (if oneCount (mutateWithMask b (insert i M)) ≤ j then
        mutationMaskWeight p (insert i M) else 0) ≤
    (if oneCount (mutateWithMask a M) ≤ j then mutationMaskWeight p M else 0) +
      (if oneCount (mutateWithMask a (insert i M)) ≤ j then
        mutationMaskWeight p (insert i M) else 0)
  simp only [hswap₁, hswap₂, hcount]
  by_cases hzero : oneCount (mutateWithMask a M) ≤ j
  · by_cases hone : oneCount (mutateWithMask a M) + 1 ≤ j
    · simp [hzero, hone]
    · simpa [hzero, hone] using hweight
  · have hone : ¬oneCount (mutateWithMask a M) + 1 ≤ j := by omega
    simp [hzero, hone]

/-- Witt (2013), journal Lemma 6.1: independent bit mutation with `p≤1/2`
preserves Hamming-count stochastic order. The exact finite mask law supplies
all algorithm-specific facts, without selection or conditional-kernel premises. -/
theorem independentBitMutation_oneCount_cdf_antitone
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (a b : BitString n) (hab : oneCount a ≤ oneCount b) (j : ℕ) :
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask b M) ≤ j) ≤
    finiteEventMass (mutationMaskWeight p)
      (fun M : MutationMask n => oneCount (mutateWithMask a M) ≤ j) := by
  classical
  have hgap : ∀ d : ℕ, ∀ u v : BitString n,
      oneCount v = oneCount u + d →
      finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask v M) ≤ j) ≤
      finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask u M) ≤ j) := by
    intro d
    induction d with
    | zero =>
        intro u v huv
        exact le_of_eq (mutationCDF_equal_count p u v (by omega) j).symm
    | succ d ih =>
        intro u v huv
        have hexists : ∃ i : Fin n, u i = false := by
          by_contra hnone
          push Not at hnone
          have hu : u = allOnes n := by
            funext i
            have hi := Bool.eq_true_of_not_eq_false (hnone i)
            simpa [allOnes] using hi
          have hun : oneCount u = n := by rw [hu]; exact oneCount_allOnes n
          have hvn := oneCount_le v
          omega
        obtain ⟨i, hi⟩ := hexists
        let u' := mutateWithMask u {i}
        have hstep : oneCount u' = oneCount u + 1 :=
          oneCount_mutate_single_of_false u i hi
        have hrem : oneCount v = oneCount u' + d := by omega
        exact (ih u' v hrem).trans (mutationCDF_adjacent hp0 hpHalf u i hi j)
  exact hgap (oneCount b - oneCount a) a b (by omega)

end ECRuntime
