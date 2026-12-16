import ECRuntime.IndependentBitFactorialMoment

open scoped BigOperators
namespace ECRuntime

private theorem sum_masks_split_blocks {n : ℕ} (S : MutationMask n)
    (g : MutationMask n → MutationMask n → ℝ) :
    (∑ M : MutationMask n, g (S ∩ M) (Sᶜ ∩ M)) =
      ∑ A ∈ S.powerset, ∑ B ∈ (Sᶜ).powerset, g A B := by
  classical
  have hjoin (M : MutationMask n) : (S ∩ M) ∪ (Sᶜ ∩ M) = M := by
    ext j
    by_cases hj : j ∈ S <;> simp [hj]
  calc
    (∑ M : MutationMask n, g (S ∩ M) (Sᶜ ∩ M)) =
        ∑ AB ∈ S.powerset ×ˢ (Sᶜ).powerset, g AB.1 AB.2 := by
      refine Finset.sum_bij (fun M _ => (S ∩ M, Sᶜ ∩ M)) ?_ ?_ ?_ ?_
      · intro M _
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
            Finset.mem_powerset.mpr Finset.inter_subset_left⟩
      · intro M _ N _ he
        have hu := congrArg (fun AB : MutationMask n × MutationMask n => AB.1 ∪ AB.2) he
        simpa only [hjoin] using hu
      · rintro ⟨A, B⟩ hAB
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
        have hAS : A ⊆ S := Finset.mem_powerset.mp hA
        have hBC : B ⊆ Sᶜ := Finset.mem_powerset.mp hB
        refine ⟨A ∪ B, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · ext j
          have hAj : j ∈ A → j ∈ S := fun h => hAS h
          have hBj : j ∈ B → j ∉ S := fun h => Finset.mem_compl.mp (hBC h)
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        · ext j
          have hAj : j ∈ A → j ∈ S := fun h => hAS h
          have hBj : j ∈ B → j ∉ S := fun h => Finset.mem_compl.mp (hBC h)
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          tauto
      · intro M _
        rfl
    _ = _ := Finset.sum_product S.powerset (Sᶜ).powerset (fun AB => g AB.1 AB.2)

private theorem mutationMaskWeight_union_blocks {n : ℕ} (p : ℝ) (S A B : MutationMask n)
    (hA : A ⊆ S) (hB : B ⊆ Sᶜ) :
    mutationMaskWeight p (A ∪ B) =
      (p ^ A.card * (1 - p) ^ (S.card - A.card)) *
        (p ^ B.card * (1 - p) ^ ((Sᶜ).card - B.card)) := by
  classical
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j hjA hjB
    exact (Finset.mem_compl.mp (hB hjB)) (hA hjA)
  have hAc : A.card ≤ S.card := Finset.card_le_card hA
  have hBc : B.card ≤ (Sᶜ).card := Finset.card_le_card hB
  have hSn : S.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hN : S.card + (Sᶜ).card = n := by
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  have hexp : n - (A.card + B.card) = (S.card - A.card) + ((Sᶜ).card - B.card) := by omega
  unfold mutationMaskWeight
  rw [Finset.card_union_of_disjoint hd, hexp, pow_add, pow_add]
  ring

private theorem sum_powerset_by_card {n : ℕ} (S : MutationMask n) (g : ℕ → ℝ) :
    (∑ A ∈ S.powerset, g A.card) =
      ∑ u ∈ Finset.range (S.card + 1), (Nat.choose S.card u : ℝ) * g u := by
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro u _
  simpa only [nsmul_eq_mul] using (Finset.sum_powersetCard u S g)

/-- Actual independent-bit joint flip shells on a coordinate block and its
complement. This is an exact polynomial identity, not a shell-law premise. -/
theorem independentBitMask_jointCard_sum {n : ℕ} (p : ℝ) (S : MutationMask n)
    (f : ℕ → ℕ → ℝ) :
    (∑ M : MutationMask n,
      mutationMaskWeight p M * f (S ∩ M).card (Sᶜ ∩ M).card) =
      ∑ u ∈ Finset.range (S.card + 1), ∑ v ∈ Finset.range ((Sᶜ).card + 1),
        (Nat.choose S.card u : ℝ) * (Nat.choose (Sᶜ).card v : ℝ) *
          p ^ u * (1 - p) ^ (S.card - u) *
          p ^ v * (1 - p) ^ ((Sᶜ).card - v) * f u v := by
  classical
  have hjoin (M : MutationMask n) : (S ∩ M) ∪ (Sᶜ ∩ M) = M := by
    ext j
    by_cases hj : j ∈ S <;> simp [hj]
  calc
    (∑ M : MutationMask n,
        mutationMaskWeight p M * f (S ∩ M).card (Sᶜ ∩ M).card) =
        ∑ M : MutationMask n,
          mutationMaskWeight p ((S ∩ M) ∪ (Sᶜ ∩ M)) * f (S ∩ M).card (Sᶜ ∩ M).card := by
      apply Finset.sum_congr rfl
      intro M _
      rw [hjoin]
    _ = ∑ A ∈ S.powerset, ∑ B ∈ (Sᶜ).powerset,
        mutationMaskWeight p (A ∪ B) * f A.card B.card :=
      sum_masks_split_blocks S (fun A B => mutationMaskWeight p (A ∪ B) * f A.card B.card)
    _ = ∑ A ∈ S.powerset, ∑ B ∈ (Sᶜ).powerset,
        (p ^ A.card * (1 - p) ^ (S.card - A.card)) *
          (p ^ B.card * (1 - p) ^ ((Sᶜ).card - B.card)) * f A.card B.card := by
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      rw [mutationMaskWeight_union_blocks p S A B
        (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)]
    _ = ∑ u ∈ Finset.range (S.card + 1), (Nat.choose S.card u : ℝ) *
        (∑ B ∈ (Sᶜ).powerset, (p ^ u * (1 - p) ^ (S.card - u)) *
          (p ^ B.card * (1 - p) ^ ((Sᶜ).card - B.card)) * f u B.card) :=
      sum_powerset_by_card S (fun u => ∑ B ∈ (Sᶜ).powerset,
        (p ^ u * (1 - p) ^ (S.card - u)) *
          (p ^ B.card * (1 - p) ^ ((Sᶜ).card - B.card)) * f u B.card)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [sum_powerset_by_card (Sᶜ) (fun v =>
        (p ^ u * (1 - p) ^ (S.card - u)) *
          (p ^ v * (1 - p) ^ ((Sᶜ).card - v)) * f u v)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

end ECRuntime
