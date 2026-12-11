import ECRuntime.PotentialRuntimeTailRecursion
import ECRuntime.LeadingOnesResidence

open scoped BigOperators
namespace ECRuntime.MuPlusOne

/-! Full indexed populations with uniform parent choice and canonical uniform
worst-parent tie selection. Equal-fitness offspring are preferred. Exact source
tie probabilities remain a correspondence item; the replacement certificates
are proved for every valid worst slot, independently of that tie law. -/

/-- Indexed populations retain multiplicities and duplicate genotypes. -/
abbrev Population (mu n : ℕ) := Fin mu → BitString n

/-- Best OneMax fitness of an indexed population. -/
def best {mu n : ℕ} (P : Population mu n) : ℕ :=
  Finset.univ.sup (fun i => oneCount (P i))

/-- Number of slots at the current best fitness, including duplicates. -/
def bestMultiplicity {mu n : ℕ} (P : Population mu n) : ℕ :=
  (Finset.univ.filter (fun i => oneCount (P i) = best P)).card

private def worstSlots {mu n : ℕ} (P : Population mu n) : Finset (Fin mu) :=
  Finset.univ.filter (fun w => ∀ i, oneCount (P w) ≤ oneCount (P i))

/-- Replace a sampled slot only by an offspring of at least its fitness.
The transition samples this slot among current worst parents. -/
def replace {mu n : ℕ} (P : Population mu n) (child : BitString n) (w : Fin mu) : Population mu n :=
  if oneCount (P w) ≤ oneCount child then Function.update P w child else P

private theorem worstSlots_nonempty {mu n : ℕ} (hmu : 0 < mu) (P : Population mu n) :
    (worstSlots P).Nonempty := by
  obtain ⟨w, _hw, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin mu))
    (fun i => oneCount (P i)) ⟨⟨0, hmu⟩, Finset.mem_univ _⟩
  refine ⟨w, ?_⟩
  simp only [worstSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  exact hmin i (Finset.mem_univ i)

private noncomputable def tieWeight {mu n : ℕ} (P : Population mu n) (w : Fin mu) : ℝ :=
  if w ∈ worstSlots P then ((worstSlots P).card : ℝ)⁻¹ else 0

private theorem tieWeight_nonneg {mu n : ℕ} (P : Population mu n) (w : Fin mu) :
    0 ≤ tieWeight P w := by
  unfold tieWeight
  split_ifs <;> positivity

private theorem tieWeight_sum {mu n : ℕ} (hmu : 0 < mu) (P : Population mu n) :
    (∑ w : Fin mu, tieWeight P w) = 1 := by
  classical
  have hc : 0 < ((worstSlots P).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (worstSlots_nonempty hmu P)
  have hf : (Finset.univ : Finset (Fin mu)).filter (fun w => w ∈ worstSlots P) = worstSlots P := by
    ext w; simp
  unfold tieWeight
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc.ne'

private abbrev Outcome (mu n : ℕ) := (Fin mu × MutationMask n) × Fin mu

private noncomputable def outcomeWeight {mu n : ℕ} (p : ℝ) (P : Population mu n) (o : Outcome mu n) : ℝ :=
  (mu : ℝ)⁻¹ * mutationMaskWeight p o.1.2 * tieWeight P o.2

private def outcomeStep {mu n : ℕ} (P : Population mu n) (o : Outcome mu n) : Population mu n :=
  replace P (mutateWithMask (P o.1.1) o.1.2) o.2

/-- Actual full-population row: uniform parent, independent mask, uniform
current worst slot, and elitist replacement with offspring preference. -/
noncomputable def transition {mu n : ℕ} (p : ℝ) : TransitionMatrix (Population mu n) := by
  classical
  exact finiteRandomTransition (outcomeWeight p) outcomeStep

private theorem outcomeWeight_nonneg {mu n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Population mu n) (o : Outcome mu n) : 0 ≤ outcomeWeight p P o :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg mu))
    (mutationMaskWeight_nonneg hp0 hp1 o.1.2)) (tieWeight_nonneg P o.2)

/-- The actual population row is stochastic for positive population size. -/
theorem transition_stochastic {mu n : ℕ} (hmu : 0 < mu) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochastic (transition (mu := mu) (n := n) p) := by
  classical
  apply finiteRandomTransition_stochastic
  · exact outcomeWeight_nonneg hp0 hp1
  · intro P
    have hmuR : (mu : ℝ) ≠ 0 := by exact_mod_cast hmu.ne'
    simp [Fintype.sum_prod_type, outcomeWeight, ← Finset.mul_sum,
      tieWeight_sum hmu P, mutationMaskWeight_sum, hmuR]

private theorem count_le_best {mu n : ℕ} (P : Population mu n) (i : Fin mu) :
    oneCount (P i) ≤ best P := by
  exact Finset.le_sup (f := fun j : Fin mu => oneCount (P j)) (Finset.mem_univ i)

private theorem replace_best_mono {mu n : ℕ} (P : Population mu n) (child : BitString n) (w : Fin mu) :
    best P ≤ best (replace P child w) := by
  classical
  by_cases hacc : oneCount (P w) ≤ oneCount child
  · rw [replace, if_pos hacc]
    unfold best
    apply Finset.sup_le_iff.mpr
    intro i _
    by_cases hi : i = w
    · subst i
      calc
        oneCount (P w) ≤ oneCount child := hacc
        _ = oneCount (Function.update P w child w) := by simp
        _ ≤ _ := Finset.le_sup (f := fun j : Fin mu => oneCount (Function.update P w child j)) (Finset.mem_univ w)
    · calc
        oneCount (P i) = oneCount (Function.update P w child i) := by simp [hi]
        _ ≤ _ := Finset.le_sup (f := fun j : Fin mu => oneCount (Function.update P w child j)) (Finset.mem_univ i)
  · rw [replace, if_neg hacc]

private theorem replace_strictImprovement {mu n : ℕ} (P : Population mu n) (child : BitString n)
    (w : Fin mu) (hchild : best P < oneCount child) : best P < best (replace P child w) := by
  have hacc : oneCount (P w) ≤ oneCount child := (count_le_best P w).trans hchild.le
  rw [replace, if_pos hacc]
  have hh := count_le_best (Function.update P w child) w
  rw [Function.update_self] at hh
  exact hchild.trans_le hh

private theorem replace_best_eq_of_child_best {mu n : ℕ} (P : Population mu n)
    (child : BitString n) (w : Fin mu) (hchild : oneCount child = best P) :
    best (replace P child w) = best P := by
  classical
  have hacc : oneCount (P w) ≤ oneCount child := by rw [hchild]; exact count_le_best P w
  apply le_antisymm
  · rw [replace, if_pos hacc]
    change (Finset.univ.sup (fun i : Fin mu => oneCount (Function.update P w child i))) ≤ best P
    apply Finset.sup_le_iff.mpr
    intro i _
    by_cases hi : i = w
    · subst i
      simpa only [Function.update_self] using hchild.le
    · simpa only [Function.update_of_ne hi] using (count_le_best P i)
  · exact replace_best_mono P child w

private theorem worst_not_best_of_multiplicity_lt {mu n : ℕ} (P : Population mu n)
    (w : Fin mu) (hw : w ∈ worstSlots P) (hj : bestMultiplicity P < mu) :
    oneCount (P w) ≠ best P := by
  classical
  intro heq
  have hmin : ∀ i, oneCount (P w) ≤ oneCount (P i) := by
    simpa only [worstSlots, Finset.mem_filter, Finset.mem_univ, true_and] using hw
  have hall (i : Fin mu) : oneCount (P i) = best P :=
    le_antisymm (count_le_best P i) (by simpa only [heq] using hmin i)
  have hset : Finset.univ.filter (fun i => oneCount (P i) = best P) = (Finset.univ : Finset (Fin mu)) := by
    ext i; simp [hall i]
  have hjEq : bestMultiplicity P = mu := by
    unfold bestMultiplicity
    rw [hset, Finset.card_univ, Fintype.card_fin]
  omega

private theorem replace_clone_exact {mu n : ℕ} (P : Population mu n) (child : BitString n)
    (w : Fin mu) (hw : w ∈ worstSlots P) (hj : bestMultiplicity P < mu)
    (hchild : oneCount child = best P) :
    best (replace P child w) = best P ∧ bestMultiplicity (replace P child w) = bestMultiplicity P + 1 := by
  classical
  have hbest := replace_best_eq_of_child_best P child w hchild
  have hnotBest := worst_not_best_of_multiplicity_lt P w hw hj
  have hnotMem : w ∉ Finset.univ.filter (fun i => oneCount (P i) = best P) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnotBest
  have hacc : oneCount (P w) ≤ oneCount child := by rw [hchild]; exact count_le_best P w
  have hset : Finset.univ.filter (fun i => oneCount (replace P child w i) = best (replace P child w)) =
      insert w (Finset.univ.filter (fun i => oneCount (P i) = best P)) := by
    rw [hbest, show replace P child w = Function.update P w child from if_pos hacc]
    ext i
    by_cases hi : i = w
    · subst i; simp [hchild]
    · simp [hi]
  refine ⟨hbest, ?_⟩
  unfold bestMultiplicity
  rw [hset, Finset.card_insert_of_notMem hnotMem]

/-- The actual row assigns zero mass to every population with lower best
fitness, independently of the mutation rate. -/
theorem transition_no_best_decrease {mu n : ℕ} (p : ℝ) (P Q : Population mu n)
    (hQ : best Q < best P) : transition p P Q = 0 := by
  classical
  change (∑ o : Outcome mu n, if outcomeStep P o = Q then outcomeWeight p P o else 0) = 0
  apply Finset.sum_eq_zero
  intro o _
  apply if_neg
  intro heq
  have hm := replace_best_mono P (mutateWithMask (P o.1.1) o.1.2) o.2
  change best P ≤ best (outcomeStep P o) at hm
  rw [heq] at hm
  omega

private theorem tieWeight_worst_sum {mu n : ℕ} (hmu : 0 < mu) (P : Population mu n) :
    (∑ w ∈ worstSlots P, tieWeight P w) = 1 := by
  calc
    _ = ∑ w : Fin mu, tieWeight P w := by
      apply Finset.sum_subset (Finset.subset_univ (worstSlots P))
      intro w _ hw
      simp only [tieWeight, if_neg hw]
    _ = 1 := tieWeight_sum hmu P

/-- Empty-mask reproduction of a uniformly sampled best parent gives a
genuine one-step increase in best multiplicity whenever it is below mu. -/
theorem cloneMass_lower {mu n : ℕ} (hmu : 0 < mu) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Population mu n) (hj : bestMultiplicity P < mu) :
    (bestMultiplicity P : ℝ) / (mu : ℝ) * (1 - p) ^ n ≤
      finiteEventMass (transition p P)
        (fun Q => best Q = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity Q) := by
  classical
  let B : Finset (Fin mu) := Finset.univ.filter (fun i => oneCount (P i) = best P)
  let W := worstSlots P
  let S : Finset (Outcome mu n) := (B.product {(∅ : MutationMask n)}).product W
  have hWsum : (∑ w ∈ W, tieWeight P w) = 1 := tieWeight_worst_sum hmu P
  have hrow (i : Fin mu) : (∑ w ∈ W, outcomeWeight p P ((i, ∅), w)) =
      (mu : ℝ)⁻¹ * (1 - p) ^ n := by
    change (∑ w ∈ W, (mu : ℝ)⁻¹ * mutationMaskWeight p ∅ * tieWeight P w) = _
    rw [← Finset.mul_sum, hWsum, mul_one]
    simp [mutationMaskWeight]
  have hmass : (∑ o ∈ S, outcomeWeight p P o) =
      (bestMultiplicity P : ℝ) / (mu : ℝ) * (1 - p) ^ n := by
    calc
      _ = ∑ i ∈ B, ∑ w ∈ W, outcomeWeight p P ((i, ∅), w) := by
        dsimp only [S]
        simp only [Finset.product_eq_sprod]
        rw [Finset.sum_product, Finset.sum_product]
        simp
      _ = ∑ _i ∈ B, (mu : ℝ)⁻¹ * (1 - p) ^ n := by
        apply Finset.sum_congr rfl
        intro i _; exact hrow i
      _ = (B.card : ℝ) * ((mu : ℝ)⁻¹ * (1 - p) ^ n) := by simp
      _ = _ := by
        change (bestMultiplicity P : ℝ) * ((mu : ℝ)⁻¹ * (1 - p) ^ n) = _
        rw [div_eq_mul_inv]; ring
  have hsubset (o : Outcome mu n) (ho : o ∈ S) :
      best (outcomeStep P o) = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity (outcomeStep P o) := by
    rcases o with ⟨⟨i, M⟩, w⟩
    rcases Finset.mem_product.mp ho with ⟨hiM, hw⟩
    rcases Finset.mem_product.mp hiM with ⟨hi, hM⟩
    have hM0 : M = ∅ := Finset.mem_singleton.mp hM
    subst M
    have hiBest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
    have hchild : oneCount (mutateWithMask (P i) ∅) = best P := by
      rw [mutateWithMask_empty]; exact hiBest
    have hh := replace_clone_exact P (mutateWithMask (P i) ∅) w hw hj hchild
    exact ⟨hh.1, hh.2.ge⟩
  change _ ≤ finiteEventMass (pushforwardWeight (outcomeWeight p P) (outcomeStep P))
    (fun Q => best Q = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity Q)
  rw [finiteEventMass_pushforwardWeight, ← hmass]
  exact sum_le_finiteEventMass_of_subset (outcomeWeight p P)
    (fun o => best (outcomeStep P o) = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity (outcomeStep P o))
    S (outcomeWeight_nonneg hp0 hp1 P) hsubset

private def zeroSingletonMasks {n : ℕ} (x : BitString n) : Finset (MutationMask n) :=
  (zeroPositions x).image (fun b => ({b} : MutationMask n))

private theorem zeroSingletonMasks_mass {n : ℕ} (p : ℝ) (x : BitString n) :
    (∑ M ∈ zeroSingletonMasks x, mutationMaskWeight p M) =
      (zeroCount x : ℝ) * (p * (1 - p) ^ (n - 1)) := by
  unfold zeroSingletonMasks
  rw [Finset.sum_image]
  · exact singleZeroFlipWeight_eq p x
  · intro i _ j _ hij
    exact Finset.singleton_injective hij

/-- Single-zero flips of uniformly sampled best parents give the actual
strict-best-improvement probability, without a takeover or drift assumption. -/
theorem improvementMass_lower {mu n : ℕ} (hmu : 0 < mu) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Population mu n) :
    (bestMultiplicity P : ℝ) / (mu : ℝ) * ((n - best P : ℕ) : ℝ) *
      (p * (1 - p) ^ (n - 1)) ≤
        finiteEventMass (transition p P) (fun Q => best P < best Q) := by
  classical
  let B : Finset (Fin mu) := Finset.univ.filter (fun i => oneCount (P i) = best P)
  let W := worstSlots P
  let pairs : Finset (Fin mu × MutationMask n) :=
    (B.product Finset.univ).filter (fun im => im.2 ∈ zeroSingletonMasks (P im.1))
  let S : Finset (Outcome mu n) := pairs.product W
  have hWsum : (∑ w ∈ W, tieWeight P w) = 1 := tieWeight_worst_sum hmu P
  have hrow (i : Fin mu) (M : MutationMask n) :
      (∑ w ∈ W, outcomeWeight p P ((i, M), w)) = (mu : ℝ)⁻¹ * mutationMaskWeight p M := by
    change (∑ w ∈ W, (mu : ℝ)⁻¹ * mutationMaskWeight p M * tieWeight P w) = _
    rw [← Finset.mul_sum, hWsum, mul_one]
  have hmass : (∑ o ∈ S, outcomeWeight p P o) =
      (bestMultiplicity P : ℝ) / (mu : ℝ) * ((n - best P : ℕ) : ℝ) *
        (p * (1 - p) ^ (n - 1)) := by
    calc
      _ = ∑ im ∈ pairs, (mu : ℝ)⁻¹ * mutationMaskWeight p im.2 := by
        dsimp only [S]
        simp only [Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro im _; exact hrow im.1 im.2
      _ = ∑ i ∈ B, (mu : ℝ)⁻¹ * ∑ M ∈ zeroSingletonMasks (P i), mutationMaskWeight p M := by
        dsimp only [pairs]
        rw [Finset.sum_filter]
        simp only [Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        have hf : (Finset.univ : Finset (MutationMask n)).filter
            (fun M => M ∈ zeroSingletonMasks (P i)) = zeroSingletonMasks (P i) := by
          ext M; simp
        simp only [← Finset.sum_filter, hf]
      _ = ∑ i ∈ B, (mu : ℝ)⁻¹ * ((n - best P : ℕ) : ℝ) *
          (p * (1 - p) ^ (n - 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [zeroSingletonMasks_mass]
        have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
        have hz : zeroCount (P i) = n - best P := by
          have hh := oneCount_add_zeroCount (P i)
          omega
        rw [hz]; ring
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (bestMultiplicity P : ℝ) * ((mu : ℝ)⁻¹ * ((n - best P : ℕ) : ℝ) *
          (p * (1 - p) ^ (n - 1))) = _
        rw [div_eq_mul_inv]; ring
  have hsubset (o : Outcome mu n) (ho : o ∈ S) : best P < best (outcomeStep P o) := by
    rcases o with ⟨⟨i, M⟩, w⟩
    rcases Finset.mem_product.mp ho with ⟨hipair, _hw⟩
    rcases Finset.mem_filter.mp hipair with ⟨hiM, hM⟩
    have hi : i ∈ B := (Finset.mem_product.mp hiM).1
    have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hMb⟩ := Finset.mem_image.mp hM
    change ({b} : MutationMask n) = M at hMb
    have hzero : P i b = false := (mem_zeroPositions (P i) b).mp hb
    have hchild : best P < oneCount (mutateWithMask (P i) M) := by
      rw [← hMb, oneCount_mutate_single_of_false (P i) b hzero, hibest]
      omega
    exact replace_strictImprovement P (mutateWithMask (P i) M) w hchild
  change _ ≤ finiteEventMass (pushforwardWeight (outcomeWeight p P) (outcomeStep P))
    (fun Q => best P < best Q)
  rw [finiteEventMass_pushforwardWeight, ← hmass]
  exact sum_le_finiteEventMass_of_subset (outcomeWeight p P)
    (fun o => best P < best (outcomeStep P o)) S (outcomeWeight_nonneg hp0 hp1 P) hsubset

/-- An offspring-dependent probability law on current worst parent slots.
These fields specify the selection mechanism, without assuming progress. -/
structure WorstParentPolicy (mu n : ℕ) where
  /-- Tie-choice mass for a population, actual offspring and replacement slot. -/
  weight : Population mu n → BitString n → Fin mu → ℝ
  /-- Every tie-choice mass is nonnegative. -/
  nonneg : ∀ P child w, 0 ≤ weight P child w
  /-- All replacement-slot mass is accounted for. -/
  sum_eq_one : ∀ P child, ∑ w, weight P child w = 1
  /-- Only current minimum-fitness parent slots may be chosen. -/
  support : ∀ P child w, weight P child w ≠ 0 → ∀ i, oneCount (P w) ≤ oneCount (P i)

/-- The verified canonical uniform-worst law is an admissible policy. -/
noncomputable def uniformWorstParentPolicy {mu n : ℕ} (hmu : 0 < mu) : WorstParentPolicy mu n where
  weight := fun P _child w => tieWeight P w
  nonneg := fun P _child w => tieWeight_nonneg P w
  sum_eq_one := fun P _child => tieWeight_sum hmu P
  support := by
    intro P _child w hnz
    have hw : w ∈ worstSlots P := by
      by_contra hnot
      exact hnz (by simp only [tieWeight, if_neg hnot])
    simpa only [worstSlots, Finset.mem_filter, Finset.mem_univ, true_and] using hw

private theorem policy_worst_sum {mu n : ℕ} (pi : WorstParentPolicy mu n)
    (P : Population mu n) (child : BitString n) :
    (∑ w ∈ worstSlots P, pi.weight P child w) = 1 := by
  calc
    _ = ∑ w : Fin mu, pi.weight P child w := by
      apply Finset.sum_subset (Finset.subset_univ (worstSlots P))
      intro w _ hw
      by_contra hnz
      apply hw
      simpa only [worstSlots, Finset.mem_filter, Finset.mem_univ, true_and] using pi.support P child w hnz
    _ = 1 := pi.sum_eq_one P child

private noncomputable def policyOutcomeWeight {mu n : ℕ} (pi : WorstParentPolicy mu n)
    (p : ℝ) (P : Population mu n) (o : Outcome mu n) : ℝ :=
  (mu : ℝ)⁻¹ * mutationMaskWeight p o.1.2 * pi.weight P (mutateWithMask (P o.1.1) o.1.2) o.2

private theorem policyOutcomeWeight_nonneg {mu n : ℕ} (pi : WorstParentPolicy mu n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Population mu n) (o : Outcome mu n) :
    0 ≤ policyOutcomeWeight pi p P o :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg mu))
    (mutationMaskWeight_nonneg hp0 hp1 o.1.2)) (pi.nonneg P (mutateWithMask (P o.1.1) o.1.2) o.2)

/-- Uniform-parent independent mutation followed by the supplied worst-slot
policy and actual offspring-preferred elitist replacement. -/
noncomputable def policyTransition {mu n : ℕ} (pi : WorstParentPolicy mu n) (p : ℝ) :
    TransitionMatrix (Population mu n) := by
  classical
  exact finiteRandomTransition (policyOutcomeWeight pi p) outcomeStep

/-- The full population row is stochastic for every admissible tie policy. -/
theorem policyTransition_stochastic {mu n : ℕ} (hmu : 0 < mu) (pi : WorstParentPolicy mu n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsStochastic (policyTransition pi p) := by
  classical
  apply finiteRandomTransition_stochastic
  · exact policyOutcomeWeight_nonneg pi hp0 hp1
  · intro P
    have hmuR : (mu : ℝ) ≠ 0 := by exact_mod_cast hmu.ne'
    simp [Fintype.sum_prod_type, policyOutcomeWeight, ← Finset.mul_sum,
      pi.sum_eq_one, mutationMaskWeight_sum, hmuR]

/-- Every admissible tie policy preserves the best-fitness support invariant. -/
theorem policyTransition_no_best_decrease {mu n : ℕ} (pi : WorstParentPolicy mu n) (p : ℝ)
    (P Q : Population mu n) (hQ : best Q < best P) : policyTransition pi p P Q = 0 := by
  classical
  change (∑ o : Outcome mu n, if outcomeStep P o = Q then policyOutcomeWeight pi p P o else 0) = 0
  apply Finset.sum_eq_zero
  intro o _
  apply if_neg
  intro heq
  have hm := replace_best_mono P (mutateWithMask (P o.1.1) o.1.2) o.2
  change best P ≤ best (outcomeStep P o) at hm
  rw [heq] at hm
  omega

private theorem policy_reproductionFamily_mass_lower {mu n : ℕ} (pi : WorstParentPolicy mu n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Population mu n)
    (B : Finset (Fin mu)) (F : Fin mu → Finset (MutationMask n)) (E : Population mu n → Prop)
    (hgood : ∀ i ∈ B, ∀ M ∈ F i, ∀ w ∈ worstSlots P, E (replace P (mutateWithMask (P i) M) w)) :
    (mu : ℝ)⁻¹ * (∑ i ∈ B, ∑ M ∈ F i, mutationMaskWeight p M) ≤
      finiteEventMass (policyTransition pi p P) E := by
  classical
  let pairs : Finset (Fin mu × MutationMask n) := (B.product Finset.univ).filter (fun im => im.2 ∈ F im.1)
  let S : Finset (Outcome mu n) := pairs.product (worstSlots P)
  have hrow (i : Fin mu) (M : MutationMask n) :
      (∑ w ∈ worstSlots P, policyOutcomeWeight pi p P ((i, M), w)) = (mu : ℝ)⁻¹ * mutationMaskWeight p M := by
    change (∑ w ∈ worstSlots P, (mu : ℝ)⁻¹ * mutationMaskWeight p M *
      pi.weight P (mutateWithMask (P i) M) w) = _
    rw [← Finset.mul_sum, policy_worst_sum pi P (mutateWithMask (P i) M), mul_one]
  have hmass : (∑ o ∈ S, policyOutcomeWeight pi p P o) =
      (mu : ℝ)⁻¹ * (∑ i ∈ B, ∑ M ∈ F i, mutationMaskWeight p M) := by
    calc
      _ = ∑ im ∈ pairs, (mu : ℝ)⁻¹ * mutationMaskWeight p im.2 := by
        dsimp only [S]
        simp only [Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro im _; exact hrow im.1 im.2
      _ = ∑ i ∈ B, (mu : ℝ)⁻¹ * ∑ M ∈ F i, mutationMaskWeight p M := by
        dsimp only [pairs]
        rw [Finset.sum_filter]
        simp only [Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        have hf : (Finset.univ : Finset (MutationMask n)).filter (fun M => M ∈ F i) = F i := by
          ext M; simp
        simp only [← Finset.sum_filter, hf]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hsubset (o : Outcome mu n) (ho : o ∈ S) : E (outcomeStep P o) := by
    rcases o with ⟨⟨i, M⟩, w⟩
    rcases Finset.mem_product.mp ho with ⟨hipair, hw⟩
    rcases Finset.mem_filter.mp hipair with ⟨hiM, hM⟩
    exact hgood i (Finset.mem_product.mp hiM).1 M hM w hw
  change _ ≤ finiteEventMass (pushforwardWeight (policyOutcomeWeight pi p P) (outcomeStep P)) E
  rw [finiteEventMass_pushforwardWeight, ← hmass]
  exact sum_le_finiteEventMass_of_subset (policyOutcomeWeight pi p P) (fun o => E (outcomeStep P o))
    S (policyOutcomeWeight_nonneg pi hp0 hp1 P) hsubset

private theorem replace_count_mono {mu n : ℕ} (P : Population mu n) (child : BitString n)
    (w i : Fin mu) : oneCount (P i) ≤ oneCount (replace P child w i) := by
  classical
  by_cases hacc : oneCount (P w) ≤ oneCount child
  · rw [replace, if_pos hacc]
    by_cases hi : i = w
    · subst i; simpa only [Function.update_self] using hacc
    · simp only [Function.update_of_ne hi, le_refl]
  · rw [replace, if_neg hacc]

private theorem replace_flatBest_multiplicity_mono {mu n : ℕ} (P : Population mu n)
    (child : BitString n) (w : Fin mu) (hbest : best (replace P child w) = best P) :
    bestMultiplicity P ≤ bestMultiplicity (replace P child w) := by
  classical
  unfold bestMultiplicity
  apply Finset.card_le_card
  intro i hi
  have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  apply le_antisymm (count_le_best (replace P child w) i)
  rw [hbest, ← hibest]
  exact replace_count_mono P child w i

/-- On every actual step with unchanged best fitness, best multiplicity
cannot decrease. This supplies the full-state takeover support invariant. -/
theorem policyTransition_no_flatBest_multiplicity_decrease {mu n : ℕ}
    (pi : WorstParentPolicy mu n) (p : ℝ) (P Q : Population mu n)
    (hbest : best Q = best P) (hj : bestMultiplicity Q < bestMultiplicity P) :
    policyTransition pi p P Q = 0 := by
  classical
  change (∑ o : Outcome mu n, if outcomeStep P o = Q then policyOutcomeWeight pi p P o else 0) = 0
  apply Finset.sum_eq_zero
  intro o _
  apply if_neg
  intro heq
  have hsame : best (outcomeStep P o) = best P := by rw [heq]; exact hbest
  have hmono := replace_flatBest_multiplicity_mono P (mutateWithMask (P o.1.1) o.1.2) o.2 hsame
  change bestMultiplicity P ≤ bestMultiplicity (outcomeStep P o) at hmono
  rw [heq] at hmono
  omega

/-- Best-parent cloning has the source multiplicity-growth bound for EVERY
offspring-dependent admissible worst-slot law. -/
theorem policyTransition_cloneMass_lower {mu n : ℕ} (pi : WorstParentPolicy mu n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Population mu n) (hj : bestMultiplicity P < mu) :
    (bestMultiplicity P : ℝ) / (mu : ℝ) * (1 - p) ^ n ≤
      finiteEventMass (policyTransition pi p P)
        (fun Q => best Q = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity Q) := by
  classical
  let B : Finset (Fin mu) := Finset.univ.filter (fun i => oneCount (P i) = best P)
  have hclone := policy_reproductionFamily_mass_lower pi hp0 hp1 P B (fun _ => {(∅ : MutationMask n)})
    (fun Q => best Q = best P ∧ bestMultiplicity P + 1 ≤ bestMultiplicity Q) (by
      intro i hi M hM w hw
      have hM0 : M = ∅ := Finset.mem_singleton.mp hM
      subst M
      have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
      have hh := replace_clone_exact P (mutateWithMask (P i) ∅) w hw hj
        (by simpa only [mutateWithMask_empty] using hibest)
      exact ⟨hh.1, hh.2.ge⟩)
  have hbase : (mu : ℝ)⁻¹ * (∑ i ∈ B, ∑ M ∈ ({∅} : Finset (MutationMask n)), mutationMaskWeight p M) =
      (bestMultiplicity P : ℝ) / (mu : ℝ) * (1 - p) ^ n := by
    simp only [Finset.sum_singleton, mutationMaskWeight, Finset.card_empty, pow_zero, Nat.sub_zero, one_mul]
    rw [Finset.sum_const, nsmul_eq_mul]
    change (mu : ℝ)⁻¹ * ((bestMultiplicity P : ℝ) * (1 - p) ^ n) = _
    rw [div_eq_mul_inv]; ring
  rw [hbase] at hclone
  exact hclone

/-- Strict improvement has the source single-zero-flip lower bound under
every admissible worst-parent policy, with duplicate parent slots retained. -/
theorem policyTransition_improvementMass_lower {mu n : ℕ} (pi : WorstParentPolicy mu n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Population mu n) :
    (bestMultiplicity P : ℝ) / (mu : ℝ) * ((n - best P : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)) ≤
      finiteEventMass (policyTransition pi p P) (fun Q => best P < best Q) := by
  classical
  let B : Finset (Fin mu) := Finset.univ.filter (fun i => oneCount (P i) = best P)
  have hstep := policy_reproductionFamily_mass_lower pi hp0 hp1 P B (fun i => zeroSingletonMasks (P i))
    (fun Q => best P < best Q) (by
      intro i hi M hM w _hw
      have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
      obtain ⟨b, hb, hMb⟩ := Finset.mem_image.mp hM
      have hzero : P i b = false := (mem_zeroPositions (P i) b).mp hb
      have hchild : best P < oneCount (mutateWithMask (P i) M) := by
        rw [← hMb, oneCount_mutate_single_of_false (P i) b hzero, hibest]
        omega
      exact replace_strictImprovement P (mutateWithMask (P i) M) w hchild)
  have hbase : (mu : ℝ)⁻¹ * (∑ i ∈ B, ∑ M ∈ zeroSingletonMasks (P i), mutationMaskWeight p M) =
      (bestMultiplicity P : ℝ) / (mu : ℝ) * ((n - best P : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)) := by
    have hsum : (∑ i ∈ B, ∑ M ∈ zeroSingletonMasks (P i), mutationMaskWeight p M) =
        ∑ i ∈ B, ((n - best P : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [zeroSingletonMasks_mass]
      have hibest : oneCount (P i) = best P := (Finset.mem_filter.mp hi).2
      have hz : zeroCount (P i) = n - best P := by have hh := oneCount_add_zeroCount (P i); omega
      rw [hz]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    change (mu : ℝ)⁻¹ * ((bestMultiplicity P : ℝ) * (((n - best P : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)))) = _
    rw [div_eq_mul_inv]; ring
  rw [hbase] at hstep
  exact hstep


private noncomputable def phaseCharge (A : ℝ) (B : ℕ → ℝ) (c : ℕ → ℕ) (i j : ℕ) : ℝ :=
  A * (∑ s ∈ Finset.Ico j (c i), (s : ℝ)⁻¹) + B i

private noncomputable def remainingCharge (k : ℕ) (A : ℝ) (B : ℕ → ℝ) (c : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if i < k then phaseCharge A B c i j + ∑ l ∈ Finset.Ico (i + 1) k, phaseCharge A B c l 1 else 0

private theorem reciprocalTail_antitone {j j' t : ℕ} (hjj' : j ≤ j') :
    (∑ s ∈ Finset.Ico j' t, (s : ℝ)⁻¹) ≤ ∑ s ∈ Finset.Ico j t, (s : ℝ)⁻¹ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨hlo, hhi⟩
    exact Finset.mem_Ico.mpr ⟨hjj'.trans hlo, hhi⟩
  · intro s _ _; positivity

private theorem reciprocalTail_step {j t : ℕ} (hjt : j < t) :
    (∑ s ∈ Finset.Ico (j + 1) t, (s : ℝ)⁻¹) + (j : ℝ)⁻¹ = ∑ s ∈ Finset.Ico j t, (s : ℝ)⁻¹ := by
  rw [Nat.Ico_succ_left_eq_erase_Ico]
  exact Finset.sum_erase_add _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hjt⟩)

private theorem sum_Ico_head (f : ℕ → ℝ) {i k : ℕ} (hi : i < k) :
    (∑ l ∈ Finset.Ico i k, f l) = f i + ∑ l ∈ Finset.Ico (i + 1) k, f l := by
  have hh := Finset.sum_erase_add (Finset.Ico i k) f (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩)
  rw [← Nat.Ico_succ_left_eq_erase_Ico] at hh
  linarith

private theorem phaseCharge_nonneg {A : ℝ} (hA : 0 ≤ A) {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (c : ℕ → ℕ) (i j : ℕ) : 0 ≤ phaseCharge A B c i j := by
  exact add_nonneg (mul_nonneg hA (Finset.sum_nonneg (fun s _ => by positivity))) (hB i)

private theorem phaseCharge_antitone {A : ℝ} (hA : 0 ≤ A) (B : ℕ → ℝ) (c : ℕ → ℕ)
    (i : ℕ) {j j' : ℕ} (hjj' : j ≤ j') : phaseCharge A B c i j' ≤ phaseCharge A B c i j := by
  exact add_le_add (mul_le_mul_of_nonneg_left (reciprocalTail_antitone (t := c i) hjj') hA) le_rfl

private theorem phaseCharge_clone_drop {A : ℝ} (hA : 0 ≤ A) (B : ℕ → ℝ) (c : ℕ → ℕ)
    (i : ℕ) {j j' : ℕ} (hj : j < c i) (hjj' : j + 1 ≤ j') :
    phaseCharge A B c i j' + A * (j : ℝ)⁻¹ ≤ phaseCharge A B c i j := by
  have hh := reciprocalTail_antitone (t := c i) hjj'
  calc
    _ ≤ (A * (∑ s ∈ Finset.Ico (j + 1) (c i), (s : ℝ)⁻¹) + B i) + A * (j : ℝ)⁻¹ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh hA) le_rfl) le_rfl
    _ = A * ((∑ s ∈ Finset.Ico (j + 1) (c i), (s : ℝ)⁻¹) + (j : ℝ)⁻¹) + B i := by ring
    _ = _ := by rw [reciprocalTail_step hj]; rfl

private theorem remainingCharge_nonneg (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (c : ℕ → ℕ) (i j : ℕ) : 0 ≤ remainingCharge k A B c i j := by
  unfold remainingCharge
  split_ifs
  · exact add_nonneg (phaseCharge_nonneg hA hB c i j)
      (Finset.sum_nonneg (fun l _ => phaseCharge_nonneg hA hB c l 1))
  · exact le_rfl

private theorem remainingCharge_upper (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (B : ℕ → ℝ) (c : ℕ → ℕ) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    remainingCharge k A B c i j ≤ ∑ l ∈ Finset.Ico i k, phaseCharge A B c l 1 := by
  by_cases hi : i < k
  · rw [remainingCharge, if_pos hi, sum_Ico_head _ hi]
    exact add_le_add (phaseCharge_antitone hA B c i hj) le_rfl
  · have he : Finset.Ico i k = ∅ := by
      ext l
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    simp only [remainingCharge, if_neg hi, he, Finset.sum_empty, le_refl]

private theorem remainingCharge_flat_le (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (B : ℕ → ℝ) (c : ℕ → ℕ) (i : ℕ) {j j' : ℕ} (hjj' : j ≤ j') :
    remainingCharge k A B c i j' ≤ remainingCharge k A B c i j := by
  unfold remainingCharge
  split_ifs
  · exact add_le_add (phaseCharge_antitone hA B c i hjj') le_rfl
  · exact le_rfl

private theorem remainingCharge_clone_drop {k : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (B : ℕ → ℝ) (c : ℕ → ℕ) {i j j' : ℕ} (hi : i < k) (hj : j < c i) (hjj' : j + 1 ≤ j') :
    remainingCharge k A B c i j' + A * (j : ℝ)⁻¹ ≤ remainingCharge k A B c i j := by
  rw [remainingCharge, if_pos hi, remainingCharge, if_pos hi]
  have hh := phaseCharge_clone_drop hA B c i hj hjj'
  linarith

private theorem remainingCharge_jump_drop {k : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (c : ℕ → ℕ)
    {i i' j j' : ℕ} (hi : i < k) (hii' : i < i') (hj' : 1 ≤ j') :
    remainingCharge k A B c i' j' + phaseCharge A B c i j ≤ remainingCharge k A B c i j := by
  have hu := remainingCharge_upper k hA B c i' hj'
  have hs : (∑ l ∈ Finset.Ico i' k, phaseCharge A B c l 1) ≤
      ∑ l ∈ Finset.Ico (i + 1) k, phaseCharge A B c l 1 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨hlo, hhi⟩
      exact Finset.mem_Ico.mpr ⟨by omega, hhi⟩
    · intro l _ _; exact phaseCharge_nonneg hA hB c l 1
  rw [show remainingCharge k A B c i j = phaseCharge A B c i j +
    ∑ l ∈ Finset.Ico (i + 1) k, phaseCharge A B c l 1 by simp only [remainingCharge, if_pos hi]]
  linarith

private theorem population_bounds {mu n : ℕ} (hmu : 0 < mu) (P : Population mu n) :
    best P ≤ n ∧ 0 < bestMultiplicity P ∧ bestMultiplicity P ≤ mu := by
  classical
  have hb : best P ≤ n := by
    apply Finset.sup_le_iff.mpr
    intro i _; exact oneCount_le (P i)
  have hm : 0 < bestMultiplicity P := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin mu))
      ⟨⟨0, hmu⟩, Finset.mem_univ _⟩ (fun i => oneCount (P i))
    apply Finset.card_pos.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  have hmUpper : bestMultiplicity P ≤ mu := by
    have hh := Finset.card_filter_le (Finset.univ : Finset (Fin mu)) (fun i => oneCount (P i) = best P)
    simpa only [bestMultiplicity, Finset.card_univ, Fintype.card_fin] using hh
  exact ⟨hb, hm, hmUpper⟩

/-- The actual population runtime has a finite phase-sum upper bound for any
chosen takeover caps between one and mu. All progress facts are discharged
from the genuine policy transition; no projected Markov or runtime premise is used. -/
theorem policyTransition_runtimeSup_le_phaseSum {mu n : ℕ} (hmu : 0 < mu)
    (pi : WorstParentPolicy mu n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : k ≤ n) (c : ℕ → ℕ) (hc : ∀ i < k, 1 ≤ c i ∧ c i ≤ mu)
    (P : Population mu n) :
    runtimeSup (policyTransition pi p) ({Q : Population mu n | k ≤ best Q} : Set (Population mu n)) P ≤
      ENNReal.ofReal (Finset.sum (Finset.Ico (best P) k) (fun i =>
        ((mu : ℝ) / (1 - p) ^ n) * (∑ j ∈ Finset.Ico 1 (c i), (j : ℝ)⁻¹) +
          (mu : ℝ) / ((c i : ℝ) * ((n - i : ℕ) : ℝ) * p * (1 - p) ^ (n - 1)))) := by
  classical
  let K := policyTransition pi p
  let A : ℝ := (mu : ℝ) / (1 - p) ^ n
  let B : ℕ → ℝ := fun i => (mu : ℝ) / ((c i : ℝ) * ((n - i : ℕ) : ℝ) * p * (1 - p) ^ (n - 1))
  let R : Population mu n → ℝ := fun Q => remainingCharge k A B c (best Q) (bestMultiplicity Q)
  have hK := policyTransition_stochastic hmu pi hp0.le hp1.le
  have hmuR : 0 < (mu : ℝ) := by exact_mod_cast hmu
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : ∀ i, 0 ≤ B i := by intro i; dsimp only [B]; positivity
  have hRnonneg : ∀ Q, 0 ≤ R Q := fun Q => remainingCharge_nonneg k hA.le hB c _ _
  have hR : IsRuntimeSuperSolution K ({Q : Population mu n | k ≤ best Q} : Set (Population mu n)) R := by
    constructor
    · intro Q hQ
      have hnot : ¬ best Q < k := by change k ≤ best Q at hQ; omega
      simp only [R, remainingCharge, if_neg hnot]
    · intro X hX
      change ¬ k ≤ best X at hX
      have hi : best X < k := by omega
      let i := best X
      let j := bestMultiplicity X
      have hjN : 0 < j := (population_bounds hmu X).2.1
      have hjR : 0 < (j : ℝ) := by exact_mod_cast hjN
      have hsupport (Q : Population mu n) (hXQ : 0 < K X Q) :
          best X ≤ best Q ∧ (best Q = best X → bestMultiplicity X ≤ bestMultiplicity Q) := by
        constructor
        · by_contra hh
          have hz := policyTransition_no_best_decrease pi p X Q (by omega)
          change K X Q = 0 at hz
          rw [hz] at hXQ
          exact (lt_irrefl 0) hXQ
        · intro heq
          by_contra hh
          have hz := policyTransition_no_flatBest_multiplicity_decrease pi p X Q heq (by omega)
          change K X Q = 0 at hz
          rw [hz] at hXQ
          exact (lt_irrefl 0) hXQ
      have hAll (Q : Population mu n) (hXQ : 0 < K X Q) : R Q ≤ R X := by
        rcases hsupport Q hXQ with ⟨hb, hm⟩
        by_cases heq : best Q = best X
        · change remainingCharge k A B c (best Q) (bestMultiplicity Q) ≤ _
          rw [heq]
          exact remainingCharge_flat_le k hA.le B c (best X) (hm heq)
        · have hstrict : best X < best Q := by omega
          have hdrop := remainingCharge_jump_drop (j := j) hA.le hB c hi hstrict
            (Nat.succ_le_of_lt (population_bounds hmu Q).2.1)
          have hcurrent := phaseCharge_nonneg hA.le hB c i j
          change remainingCharge k A B c (best Q) (bestMultiplicity Q) ≤ _
          change remainingCharge k A B c (best Q) (bestMultiplicity Q) + phaseCharge A B c i j ≤ R X at hdrop
          linarith
      by_cases hjcap : j < c i
      · let d : ℝ := A * (j : ℝ)⁻¹
        have hd : 0 < d := mul_pos hA (inv_pos.mpr hjR)
        let E : Population mu n → Prop := fun Q => best Q = best X ∧ j + 1 ≤ bestMultiplicity Q
        have hEvent (Q : Population mu n) (_hXQ : 0 < K X Q) (hE : E Q) : R Q + d ≤ R X := by
          rcases hE with ⟨hb, hm⟩
          change remainingCharge k A B c (best Q) (bestMultiplicity Q) + d ≤ _
          rw [hb]
          exact remainingCharge_clone_drop hA.le B c hi hjcap hm
        have hm := policyTransition_cloneMass_lower pi hp0.le hp1.le X (hjcap.trans_le (hc i hi).2)
        change (j : ℝ) / (mu : ℝ) * (1 - p) ^ n ≤ finiteEventMass (K X) E at hm
        have hcancel : d * ((j : ℝ) / (mu : ℝ) * (1 - p) ^ n) = 1 := by
          dsimp only [d, A]
          field_simp [hmuR.ne', hjR.ne', (pow_pos hq n).ne']
        have hOne : 1 ≤ d * finiteEventMass (K X) E := by
          rw [← hcancel]
          exact mul_le_mul_of_nonneg_left hm hd.le
        have hw := weightedExpectation_add_eventMass_mul_le_of_positive_support
          (K X) E R (R X) d (hK.1 X) (hK.2 X) hAll hEvent
        change 1 + (∑ Q : Population mu n, K X Q * R Q) ≤ R X
        linarith
      · have hcap : c i ≤ j := Nat.le_of_not_gt hjcap
        have hcR : 0 < (c i : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hc i hi).1)
        have hin : i < n := hi.trans_le hk
        have hdiR : 0 < ((n - i : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hin)
        let d : ℝ := B i
        have hd : 0 < d := by dsimp only [d, B]; positivity
        have htail : Finset.Ico j (c i) = ∅ := by
          ext s
          simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
          omega
        have hphase : phaseCharge A B c i j = B i := by
          simp only [phaseCharge, htail, Finset.sum_empty, mul_zero, zero_add]
        let E : Population mu n → Prop := fun Q => best X < best Q
        have hEvent (Q : Population mu n) (_hXQ : 0 < K X Q) (hE : E Q) : R Q + d ≤ R X := by
          have hh := remainingCharge_jump_drop (j := j) hA.le hB c hi hE
            (Nat.succ_le_of_lt (population_bounds hmu Q).2.1)
          change remainingCharge k A B c (best Q) (bestMultiplicity Q) + phaseCharge A B c i j ≤ R X at hh
          rw [hphase] at hh
          exact hh
        have hm := policyTransition_improvementMass_lower pi hp0.le hp1.le X
        change (j : ℝ) / (mu : ℝ) * ((n - i : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)) ≤ finiteEventMass (K X) E at hm
        have hcle : (c i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hcap
        have hmcap : (c i : ℝ) / (mu : ℝ) * ((n - i : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1)) ≤ finiteEventMass (K X) E := by
          apply le_trans _ hm
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcle hmuR.le) hdiR.le)
            (mul_nonneg hp0.le (pow_nonneg hq.le _))
        have hcancel : d * ((c i : ℝ) / (mu : ℝ) * ((n - i : ℕ) : ℝ) * (p * (1 - p) ^ (n - 1))) = 1 := by
          dsimp only [d, B]
          field_simp [hmuR.ne', hcR.ne', hdiR.ne', hp0.ne', (pow_pos hq (n - 1)).ne']
        have hOne : 1 ≤ d * finiteEventMass (K X) E := by
          rw [← hcancel]
          exact mul_le_mul_of_nonneg_left hmcap hd.le
        have hw := weightedExpectation_add_eventMass_mul_le_of_positive_support
          (K X) E R (R X) d (hK.1 X) (hK.2 X) hAll hEvent
        change 1 + (∑ Q : Population mu n, K X Q * R Q) ≤ R X
        linarith
  have hbound := runtimeSup_le_of_superSolution K ({Q : Population mu n | k ≤ best Q} : Set (Population mu n))
    hK R hRnonneg hR P
  have hu := remainingCharge_upper k hA.le B c (best P) (Nat.succ_le_of_lt (population_bounds hmu P).2.1)
  exact hbound.trans (ENNReal.ofReal_le_ofReal (by simpa only [R, phaseCharge, A, B] using hu))


private theorem source_logRatio_increment_le {N D : ℝ} (hN : 0 < N) (hD : 0 < D) :
    Real.log (N / D) ≤ 1 - (D - 1) * Real.log (N / D) + D * Real.log (N / (D + 1)) := by
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < D + 1) hD)) hD.le
  have hnorm : D * ((D + 1) / D - 1) = 1 := by
    field_simp [hD.ne']
    ring
  rw [hnorm] at hh
  have hid : (1 - (D - 1) * Real.log (N / D) + D * Real.log (N / (D + 1))) -
      Real.log (N / D) = 1 - D * Real.log ((D + 1) / D) := by
    rw [Real.log_div hN.ne' hD.ne', Real.log_div hN.ne' (by positivity : D + 1 ≠ 0),
      Real.log_div (by positivity : D + 1 ≠ 0) hD.ne']
    ring
  linarith

private theorem source_logRatio_sum_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, Real.log ((n : ℝ) / ((n - i : ℕ) : ℝ))) ≤
      (k : ℝ) - ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1)) := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let g : ℕ → ℝ := fun i => (i : ℝ) - ((n - i : ℕ) : ℝ) *
    Real.log ((n : ℝ) / (((n - i : ℕ) : ℝ) + 1))
  have hstep (i : ℕ) (hi : i < n) :
      Real.log ((n : ℝ) / ((n - i : ℕ) : ℝ)) ≤ g (i + 1) - g i := by
    have hD : 0 < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
    have hcast : ((n - (i + 1) : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : i + 1 ≤ n), Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le]
      ring
    have hden : ((n - (i + 1) : ℕ) : ℝ) + 1 = ((n - i : ℕ) : ℝ) := by rw [hcast]; ring
    have hh := source_logRatio_increment_le hN hD
    dsimp only [g]
    rw [hden, hcast, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]
  have hsum : ∀ m : ℕ, m ≤ n →
      (∑ i ∈ Finset.range m, Real.log ((n : ℝ) / ((n - i : ℕ) : ℝ))) ≤ g m - g 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hh := ih (by omega : m ≤ n)
      have hs := hstep m (by omega : m < n)
      rw [Finset.sum_range_succ]
      linarith
  have hg0 : 0 ≤ g 0 := by
    have hlog : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).2 (by linarith))
    dsimp only [g]
    simp only [Nat.cast_zero, Nat.sub_zero, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le hlog)
  calc
    _ ≤ g k - g 0 := hsum k hk
    _ ≤ g k := sub_le_self _ hg0
    _ = _ := rfl

private theorem source_reciprocalIco_eq_harmonic (t : ℕ) :
    (∑ j ∈ Finset.Ico 1 t, (j : ℝ)⁻¹) = harmonicReal (t - 1) := by
  have hs : Finset.Ico 1 t = Finset.Icc 1 (t - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hs]
  simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem source_optimizedTakeover_term_le {n mu i : ℕ} (hi : i < n) :
    (∑ j ∈ Finset.Ico 1 (min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊), (j : ℝ)⁻¹) ≤
      1 + Real.log ((n : ℝ) / ((n - i : ℕ) : ℝ)) := by
  let r : ℝ := (n : ℝ) / ((n - i : ℕ) : ℝ)
  have hD : 0 < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ hD).2
    simpa only [one_mul] using (show ((n - i : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n i)
  have hpred : min mu ⌈r⌉₊ - 1 ≤ ⌊r⌋₊ := by
    have hh := (min_le_right mu ⌈r⌉₊).trans (Nat.ceil_le_floor_add_one r)
    omega
  rw [source_reciprocalIco_eq_harmonic]
  exact (harmonicReal_mono hpred).trans
    (by simpa only [harmonicReal] using harmonic_floor_le_one_add_log r hr)

private theorem source_sum_range_shift_of_zero (f : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (hf : f 0 = 0) :
    (∑ i ∈ Finset.range k, f i) = ∑ i ∈ Finset.range (k - 1), f (i + 1) := by
  have hh := Finset.sum_range_succ' f (k - 1)
  have he : k - 1 + 1 = k := by omega
  rw [he, hf, add_zero] at hh
  exact hh

/-- The optimized takeover caps satisfy the exact finite logarithmic sum in
source Theorem7, including the optimum target k=n. -/
theorem optimizedTakeover_sum_le_log {n mu k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    Finset.sum (Finset.range k) (fun i => Finset.sum
      (Finset.Ico 1 (min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊)) (fun j => (j : ℝ)⁻¹)) ≤
      2 * (k : ℝ) - 1 - ((n - k : ℕ) : ℝ) *
        Real.log ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1)) := by
  have hn : 0 < n := hk0.trans_le hkn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let F : ℕ → ℝ := fun i => ∑ j ∈ Finset.Ico 1
    (min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊), (j : ℝ)⁻¹
  let L : ℕ → ℝ := fun i => Real.log ((n : ℝ) / ((n - i : ℕ) : ℝ))
  have hF0 : F 0 = 0 := by
    have hr : (n : ℝ) / ((n - 0 : ℕ) : ℝ) = 1 := by simp only [Nat.sub_zero, div_self hN.ne']
    have hcap : min mu ⌈(n : ℝ) / ((n - 0 : ℕ) : ℝ)⌉₊ ≤ 1 := by
      rw [hr]
      simp
    have he : Finset.Ico 1 (min mu ⌈(n : ℝ) / ((n - 0 : ℕ) : ℝ)⌉₊) = ∅ := by
      exact Finset.Ico_eq_empty_of_le hcap
    simp only [F, he, Finset.sum_empty]
  have hL0 : L 0 = 0 := by simp only [L, Nat.sub_zero, div_self hN.ne', Real.log_one]
  have hF (i : ℕ) (hi : i < k) : F i ≤ 1 + L i := source_optimizedTakeover_term_le (hi.trans_le hkn)
  have hsum : (∑ i ∈ Finset.range k, F i) ≤
      ((k - 1 : ℕ) : ℝ) + ∑ i ∈ Finset.range k, L i := by
    calc
      _ = ∑ t ∈ Finset.range (k - 1), F (t + 1) := source_sum_range_shift_of_zero F hk0 hF0
      _ ≤ ∑ t ∈ Finset.range (k - 1), (1 + L (t + 1)) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' := Finset.mem_range.mp ht
        exact hF (t + 1) (by omega)
      _ = ((k - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.range (k - 1), L (t + 1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by rw [source_sum_range_shift_of_zero L hk0 hL0]
  have hlogs := source_logRatio_sum_le hn hkn
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  change (∑ i ∈ Finset.range k, F i) ≤ _
  calc
    _ ≤ ((k - 1 : ℕ) : ℝ) + ∑ i ∈ Finset.range k, L i := hsum
    _ ≤ ((k - 1 : ℕ) : ℝ) + ((k : ℝ) - ((n - k : ℕ) : ℝ) *
        Real.log ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1))) := add_le_add le_rfl hlogs
    _ = _ := by rw [hkcast]; ring


private theorem source_waiting_cut {n mu : ℕ} (hn : 0 < n) (hmu : 0 < mu) :
    let b := ⌊(n : ℝ) * (1 - 1 / (mu : ℝ))⌋₊
    b < n ∧ ∀ i < n,
      (i ≤ b → (n : ℝ) ≤ ((min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) * ((n - i : ℕ) : ℝ)) ∧
      (b < i → min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊ = mu) := by
  let N : ℝ := n
  let M : ℝ := mu
  let alpha : ℝ := N * (1 - 1 / M)
  let b : ℕ := ⌊alpha⌋₊
  let c : ℕ → ℕ := fun i => min mu ⌈N / ((n - i : ℕ) : ℝ)⌉₊
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hM : 0 < M := by dsimp only [M]; exact_mod_cast hmu
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.succ_le_of_lt hmu
  have hfac : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one hM).2 hM1)
  have halpha0 : 0 ≤ alpha := mul_nonneg hN.le hfac
  have halphaEq : alpha = N - N / M := by dsimp only [alpha]; ring
  have halphaN : alpha < N := by
    rw [halphaEq]
    have hh := div_pos hN hM
    linarith
  have halphaMul : alpha * M = N * (M - 1) := by
    dsimp only [alpha]
    field_simp [hM.ne']
  have hbReal : (b : ℝ) ≤ alpha := Nat.floor_le halpha0
  have hb : b < n := by
    have hh : (b : ℝ) < (n : ℝ) := hbReal.trans_lt halphaN
    exact_mod_cast hh
  change b < n ∧ ∀ i < n,
    (i ≤ b → N ≤ (c i : ℝ) * ((n - i : ℕ) : ℝ)) ∧ (b < i → c i = mu)
  refine ⟨hb, ?_⟩
  intro i hi
  let D : ℝ := ((n - i : ℕ) : ℝ)
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.sub_pos_of_lt hi
  have hDcast : D = N - (i : ℝ) := by dsimp only [D, N]; exact Nat.cast_sub hi.le
  constructor
  · intro hib
    have hiAlpha : (i : ℝ) ≤ alpha := by
      have hh : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast hib
      exact hh.trans hbReal
    have hh := mul_le_mul_of_nonneg_right hiAlpha hM.le
    rw [halphaMul] at hh
    have hMD : N ≤ M * D := by rw [hDcast]; nlinarith only [hh]
    have hceil : ⌈N / D⌉₊ ≤ mu := Nat.ceil_le.mpr ((div_le_iff₀ hD).2 hMD)
    have hc : c i = ⌈N / D⌉₊ := min_eq_right hceil
    change N ≤ (c i : ℝ) * D
    rw [hc]
    have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (N / D)) hD.le
    rw [div_mul_cancel₀ _ hD.ne'] at hh
    exact hh
  · intro hbi
    have hAlphaI : alpha < (i : ℝ) := by
      by_contra hh
      have hib : i ≤ b := Nat.le_floor (le_of_not_gt hh)
      omega
    have hh := mul_lt_mul_of_pos_right hAlphaI hM
    rw [halphaMul] at hh
    have hMD : M * D < N := by rw [hDcast]; nlinarith only [hh]
    have hceil : mu < ⌈N / D⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hD).2 hMD)
    exact min_eq_left hceil.le

private theorem source_residualReciprocal_prefix (n : ℕ) : ∀ k : ℕ, k ≤ n →
    (∑ i ∈ Finset.range k, (((n - i : ℕ) : ℝ))⁻¹) = harmonicReal n - harmonicReal (n - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkn : k ≤ n := by omega
    have hstep : harmonicReal (n - k) = harmonicReal (n - (k + 1)) + (((n - k : ℕ) : ℝ))⁻¹ := by
      have he : n - k = n - (k + 1) + 1 := by omega
      rw [he]
      simp [harmonicReal, harmonic_succ]
    rw [Finset.sum_range_succ, ih hkn]
    linarith

private theorem source_residualReciprocal_tail (n a k : ℕ) (ha : a ≤ k) (hk : k ≤ n) :
    (∑ i ∈ Finset.Ico a k, (((n - i : ℕ) : ℝ))⁻¹) = harmonicReal (n - a) - harmonicReal (n - k) := by
  rw [Finset.sum_Ico_eq_sub _ ha, source_residualReciprocal_prefix n k hk,
    source_residualReciprocal_prefix n a (ha.trans hk)]
  ring

/-- The optimized caps satisfy the exact source waiting-cost split at the
published floor boundary, including mu=1 and the optimum target k=n. -/
theorem optimizedWaiting_sum_le_harmonic {n mu k : ℕ} (hn : 0 < n) (hmu : 0 < mu) (hk : k ≤ n) :
    let b := ⌊(n : ℝ) * (1 - 1 / (mu : ℝ))⌋₊
    Finset.sum (Finset.range k) (fun i =>
      1 / (((min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) ≤
      if k ≤ b + 1 then (k : ℝ) / (n : ℝ)
      else ((b + 1 : ℕ) : ℝ) / (n : ℝ) +
        (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ) := by
  classical
  let b : ℕ := ⌊(n : ℝ) * (1 - 1 / (mu : ℝ))⌋₊
  let c : ℕ → ℕ := fun i => min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊
  let f : ℕ → ℝ := fun i => 1 / ((c i : ℝ) * ((n - i : ℕ) : ℝ))
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut := source_waiting_cut hn hmu
  have hb : b < n := hcut.1
  have hhead (m : ℕ) (hm : m ≤ b + 1) : (∑ i ∈ Finset.range m, f i) ≤ (m : ℝ) / (n : ℝ) := by
    have hmn : m ≤ n := hm.trans (Nat.succ_le_of_lt hb)
    calc
      _ ≤ ∑ _i ∈ Finset.range m, 1 / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have him := Finset.mem_range.mp hi
        have hin : i < n := him.trans_le hmn
        have hib : i ≤ b := by omega
        exact one_div_le_one_div_of_le hN ((hcut.2 i hin).1 hib)
      _ = _ := by simp [div_eq_mul_inv]
  change (∑ i ∈ Finset.range k, f i) ≤ if k ≤ b + 1 then (k : ℝ) / (n : ℝ)
    else ((b + 1 : ℕ) : ℝ) / (n : ℝ) + (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ)
  by_cases hkb : k ≤ b + 1
  · rw [if_pos hkb]
    exact hhead k hkb
  · rw [if_neg hkb]
    have hbase : b + 1 ≤ k := by omega
    have htail : (∑ i ∈ Finset.Ico (b + 1) k, f i) =
        (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ) := by
      calc
        _ = ∑ i ∈ Finset.Ico (b + 1) k, (mu : ℝ)⁻¹ * (((n - i : ℕ) : ℝ))⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
          have hin : i < n := hhi.trans_le hk
          have hbi : b < i := by omega
          have hci : c i = mu := (hcut.2 i hin).2 hbi
          dsimp only [f]
          rw [hci]
          simp only [one_div, mul_inv_rev]
          ring
        _ = (mu : ℝ)⁻¹ * (∑ i ∈ Finset.Ico (b + 1) k, (((n - i : ℕ) : ℝ))⁻¹) :=
          (Finset.mul_sum _ _ _).symm
        _ = _ := by
          rw [source_residualReciprocal_tail n (b + 1) k hbase hk]
          have he : n - (b + 1) = n - b - 1 := by omega
          rw [he, div_eq_mul_inv]
          ring
    calc
      _ = (∑ i ∈ Finset.range (b + 1), f i) + ∑ i ∈ Finset.Ico (b + 1) k, f i :=
        (Finset.sum_range_add_sum_Ico f hbase).symm
      _ ≤ ((b + 1 : ℕ) : ℝ) / (n : ℝ) + (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ) :=
        add_le_add (hhead (b + 1) le_rfl) htail.le


/-- Source Theorem7's finite evaluation upper bound for every initial population
and every admissible offspring-dependent worst-parent policy. The initial mu
fitness evaluations are charged explicitly. -/
theorem policyTransition_source_evaluationBound {mu n : ℕ} (hmu : 0 < mu)
    (pi : WorstParentPolicy mu n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ n) (P : Population mu n) :
    let b := ⌊(n : ℝ) * (1 - 1 / (mu : ℝ))⌋₊
    let T := 2 * (k : ℝ) - 1 - ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1))
    let W := if k ≤ b + 1 then (k : ℝ) / (n : ℝ)
      else ((b + 1 : ℕ) : ℝ) / (n : ℝ) + (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ)
    (mu : ENNReal) + runtimeSup (policyTransition pi p)
        ({Q : Population mu n | k ≤ best Q} : Set (Population mu n)) P ≤
      (mu : ENNReal) + ENNReal.ofReal
        (((mu : ℝ) / (1 - p) ^ n) * T + ((mu : ℝ) / (p * (1 - p) ^ (n - 1))) * W) := by
  classical
  let b := ⌊(n : ℝ) * (1 - 1 / (mu : ℝ))⌋₊
  let T : ℝ := 2 * (k : ℝ) - 1 - ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / (((n - k : ℕ) : ℝ) + 1))
  let W : ℝ := if k ≤ b + 1 then (k : ℝ) / (n : ℝ)
    else ((b + 1 : ℕ) : ℝ) / (n : ℝ) + (harmonicReal (n - b - 1) - harmonicReal (n - k)) / (mu : ℝ)
  let A : ℝ := (mu : ℝ) / (1 - p) ^ n
  let Q : ℝ := (mu : ℝ) / (p * (1 - p) ^ (n - 1))
  let c : ℕ → ℕ := fun i => min mu ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊
  let H : ℕ → ℝ := fun i => ∑ j ∈ Finset.Ico 1 (c i), (j : ℝ)⁻¹
  let F : ℕ → ℝ := fun i => 1 / ((c i : ℝ) * ((n - i : ℕ) : ℝ))
  let C : ℕ → ℝ := fun i => A * H i + Q * F i
  have hn : 0 < n := hk0.trans_le hk
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hc : ∀ i < k, 1 ≤ c i ∧ c i ≤ mu := by
    intro i hi
    have hin : i < n := hi.trans_le hk
    have hD : 0 < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hin
    have hceil : 0 < ⌈(n : ℝ) / ((n - i : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr (div_pos hN hD)
    exact ⟨le_min (Nat.succ_le_of_lt hmu) (Nat.succ_le_of_lt hceil), min_le_left _ _⟩
  have hfactor (i : ℕ) : (mu : ℝ) / ((c i : ℝ) * ((n - i : ℕ) : ℝ) * p * (1 - p) ^ (n - 1)) = Q * F i := by
    dsimp only [Q, F]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hphase := policyTransition_runtimeSup_le_phaseSum hmu pi hp0 hp1 k hk c hc P
  have hphase' : runtimeSup (policyTransition pi p) ({R : Population mu n | k ≤ best R} : Set (Population mu n)) P ≤
      ENNReal.ofReal (Finset.sum (Finset.Ico (best P) k) C) := by
    apply hphase.trans_eq
    apply congrArg ENNReal.ofReal
    apply Finset.sum_congr rfl
    intro i _
    change A * H i + (mu : ℝ) / ((c i : ℝ) * ((n - i : ℕ) : ℝ) * p * (1 - p) ^ (n - 1)) = A * H i + Q * F i
    rw [hfactor i]
  have hCnonneg (i : ℕ) : 0 ≤ C i := by
    have hH : 0 ≤ H i := Finset.sum_nonneg (fun j _ => by positivity)
    have hF : 0 ≤ F i := by dsimp only [F]; positivity
    exact add_nonneg (mul_nonneg hA.le hH) (mul_nonneg hQ.le hF)
  have hextend : Finset.sum (Finset.Ico (best P) k) C ≤ Finset.sum (Finset.range k) C := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · intro i _ _; exact hCnonneg i
  have htakeover : (∑ i ∈ Finset.range k, H i) ≤ T := optimizedTakeover_sum_le_log (mu := mu) hk0 hk
  have hwaiting : (∑ i ∈ Finset.range k, F i) ≤ W := optimizedWaiting_sum_le_harmonic hn hmu hk
  have hscalar : Finset.sum (Finset.range k) C ≤ A * T + Q * W := by
    calc
      _ = A * (∑ i ∈ Finset.range k, H i) + Q * (∑ i ∈ Finset.range k, F i) := by
        dsimp only [C]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htakeover hA.le)
        (mul_le_mul_of_nonneg_left hwaiting hQ.le)
  change (mu : ENNReal) + runtimeSup (policyTransition pi p)
      ({R : Population mu n | k ≤ best R} : Set (Population mu n)) P ≤
    (mu : ENNReal) + ENNReal.ofReal (A * T + Q * W)
  exact add_le_add le_rfl (hphase'.trans (ENNReal.ofReal_le_ofReal (hextend.trans hscalar)))

end ECRuntime.MuPlusOne
