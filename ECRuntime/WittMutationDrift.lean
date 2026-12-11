import ECRuntime.WittMutationPotential
import ECRuntime.WittStandardDrift
import ECRuntime.StaticUnaryUnbiasedGlobalDrift
import ECRuntime.IndependentBitFactorialMoment
import Mathlib

open scoped BigOperators

namespace ECRuntime

/-!
# Stage 43: one-step drift interface for the mutation-rate parameterized Witt potential

Stage 42 introduced the potential

`V_p(x) = linearErrorPotential (wittMutationPotentialWeight p w) x`,

whose geometric base is reciprocal to the survival factor `1-p`.  This module lifts the
compiler-promoted Stage-31 one-step decomposition to that parameterized potential without
yet replaying the aggregate C3 or strict-tail estimates.

The main facts are deliberately rate-agnostic:

* accepted/rejected mutations expose the same signed coefficient change;
* a singleton zero-to-one mutation drops `V_p` by its parameterized coefficient;
* all zero-singleton masks contribute exactly `p(1-p)^(n-1) * V_p(x)`;
* C1 masks contribute zero;
* accepted or rejected C2B masks contribute zero because equal objective weights receive
  equal parameterized Witt coefficients;
* the full drift splits exactly into the singleton term plus a non-singleton remainder;
* nonnegativity of that remainder yields multiplicative drift with the exact singleton
  rate `linearSingletonRate n p`.

At `p = 1/n`, the new remainder is proved equal to the already promoted standard-rate
remainder.  Hence the general-rate branch is an exact extension of Stage 31 rather than a
parallel formalization.
-/

/-- The parameterized Witt potential is the sum of its coefficients over currently-zero bits. -/
theorem wittMutationLinearPotential_eq_sum_zeroPositions {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) :
    wittMutationLinearPotential p w x =
      ∑ i ∈ zeroPositions x, wittMutationPotentialWeight p w i := by
  exact linearErrorPotential_eq_sum_zeroPositions
    (wittMutationPotentialWeight p w) x

/-- Accepted mutations expose the raw signed parameterized-Witt potential change. -/
theorem wittMutationLinearPotential_selected_drop_of_accepts {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) (mask : MutationMask n)
    (hacc : Accepts (linearFitness w) x (mutateWithMask x mask)) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask) =
      ∑ i, flipContribution (wittMutationPotentialWeight p w) x mask i := by
  simpa [wittMutationLinearPotential] using
    (linearErrorPotential_selected_drop_of_accepts
      w (wittMutationPotentialWeight p w) x mask hacc)

/-- Rejected mutations leave the parameterized Witt potential unchanged. -/
theorem wittMutationLinearPotential_selected_drop_of_rejects {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) (mask : MutationMask n)
    (hacc : ¬ Accepts (linearFitness w) x (mutateWithMask x mask)) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask) = 0 := by
  simpa [wittMutationLinearPotential] using
    (linearErrorPotential_selected_drop_of_rejects
      w (wittMutationPotentialWeight p w) x mask hacc)

/-- A singleton zero-to-one mutation is accepted and drops the parameterized potential
by the coefficient of the improved coordinate. -/
theorem wittMutationLinearPotential_selected_single_zero_flip_drop {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (x : BitString n) (i : Fin n) (hi : x i = false) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x ({i} : MutationMask n)) =
      wittMutationPotentialWeight p w i := by
  have himprove := linearFitness_single_zero_flip_improves w hw x i hi
  have hacc : Accepts (linearFitness w) x
      (mutateWithMask x ({i} : MutationMask n)) := by
    exact le_of_lt himprove
  rw [wittMutationLinearPotential_selected_drop_of_accepts
    p w x ({i} : MutationMask n) hacc]
  simp [flipContribution, hi]

/-- One-step drift of the parameterized Witt potential written as a mutation-mask sum. -/
theorem wittMutationLinear_drift_eq_mask_sum {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) :
    driftAt (onePlusOneTransition p (linearFitness w))
        (wittMutationLinearPotential p w) x =
      ∑ mask : MutationMask n,
        mutationMaskWeight p mask *
          (wittMutationLinearPotential p w x -
            wittMutationLinearPotential p w
              (selectedAfterMask (linearFitness w) x mask)) := by
  exact onePlusOneTransition_drift_eq_mask_sum
    p (linearFitness w) (wittMutationLinearPotential p w) x

/-- The zero-singleton branch contributes exactly the singleton mutation rate times
`V_p(x)`. -/
theorem wittMutation_zeroSingleton_contribution_eq
    {n : ℕ} {p : ℝ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (x : BitString n) :
    (∑ mask ∈ zeroSingletonMasks x,
      mutationMaskWeight p mask *
        (wittMutationLinearPotential p w x -
          wittMutationLinearPotential p w
            (selectedAfterMask (linearFitness w) x mask))) =
      linearSingletonRate n p * wittMutationLinearPotential p w x := by
  let F : MutationMask n → ℝ := fun mask =>
    mutationMaskWeight p mask *
      (wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask))
  have hcoord :
      ∑ i ∈ zeroPositions x, F ({i} : MutationMask n) =
        linearSingletonRate n p * wittMutationLinearPotential p w x := by
    rw [wittMutationLinearPotential_eq_sum_zeroPositions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hzero : x i = false := (mem_zeroPositions x i).mp hi
    dsimp [F]
    rw [mutationMaskWeight_singleton,
      wittMutationLinearPotential_selected_single_zero_flip_drop p w hw x i hzero]
    rfl
  calc
    (∑ mask ∈ zeroSingletonMasks x,
      mutationMaskWeight p mask *
        (wittMutationLinearPotential p w x -
          wittMutationLinearPotential p w
            (selectedAfterMask (linearFitness w) x mask))) =
        ∑ mask ∈ zeroSingletonMasks x, F mask := by rfl
    _ = ∑ i ∈ zeroPositions x, F ({i} : MutationMask n) := by
      unfold zeroSingletonMasks
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact Finset.singleton_injective hab
    _ = linearSingletonRate n p * wittMutationLinearPotential p w x := hcoord

/-- C1 masks have zero selected drop for the parameterized Witt potential. -/
theorem wittMutationLinearPotential_selected_drop_eq_zero_of_caseC1 {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (x : BitString n) (mask : MutationMask n)
    (hC1 : IsClassicalLinearCaseC1 x mask) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask) = 0 := by
  simpa [wittMutationLinearPotential] using
    (linearErrorPotential_selected_drop_eq_zero_of_caseC1
      w (wittMutationPotentialWeight p w) hw x mask hC1)

/-- The complete C1 contribution to the parameterized Witt drift is zero. -/
theorem wittMutation_caseC1_contribution_eq_zero
    {n : ℕ} {p : ℝ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (x : BitString n) :
    (∑ mask ∈ classicalLinearCaseC1Masks x,
      mutationMaskWeight p mask *
        (wittMutationLinearPotential p w x -
          wittMutationLinearPotential p w
            (selectedAfterMask (linearFitness w) x mask))) = 0 := by
  apply Finset.sum_eq_zero
  intro mask hmask
  have hC1 : IsClassicalLinearCaseC1 x mask :=
    (mem_classicalLinearCaseC1Masks x mask).mp hmask
  rw [wittMutationLinearPotential_selected_drop_eq_zero_of_caseC1
    p w hw x mask hC1]
  ring

/-- An accepted C2B swap has zero parameterized Witt-potential drop because the two
forced coordinates have equal objective weights and therefore equal coefficients. -/
theorem wittMutationLinearPotential_selected_drop_eq_zero_of_caseC2B_of_accepts
    {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hmono : NonincreasingLinearWeights w)
    (x : BitString n) (mask : MutationMask n) (i : Fin n)
    (hB : IsClassicalLinearCaseC2B x mask i)
    (hacc : Accepts (linearFitness w) x (mutateWithMask x mask)) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask) = 0 := by
  rcases accepted_caseC2B_eq_equalWeight_pair w hw hmono x mask i hB hacc with
    ⟨j, _hj, _hji, hwji, hone, _hmask⟩
  have hzero : zeroToOneFlips x mask = {i} := hB.1
  rw [wittMutationLinearPotential_selected_drop_of_accepts p w x mask hacc,
    flipContribution_sum_eq_flip_sums, hzero, hone]
  simp only [Finset.sum_singleton]
  rw [wittMutationPotentialWeight_eq_of_weight_eq p w hwji]
  ring

/-- Rejected or accepted, every C2B mask has zero selected parameterized-Witt drop. -/
theorem wittMutationLinearPotential_selected_drop_eq_zero_of_caseC2B
    {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hmono : NonincreasingLinearWeights w)
    (x : BitString n) (mask : MutationMask n) (i : Fin n)
    (hB : IsClassicalLinearCaseC2B x mask i) :
    wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask) = 0 := by
  by_cases hacc : Accepts (linearFitness w) x (mutateWithMask x mask)
  · exact wittMutationLinearPotential_selected_drop_eq_zero_of_caseC2B_of_accepts
      p w hw hmono x mask i hB hacc
  · exact wittMutationLinearPotential_selected_drop_of_rejects p w x mask hacc

/-- Mutation masks outside the already-accounted-for zero-singleton events. -/
def wittMutationRemainderMasks {n : ℕ} (x : BitString n) : Finset (MutationMask n) :=
  Finset.univ \ zeroSingletonMasks x

/-- The parameterized and standard Stage-31 remainder partitions are literally the same
mask set. -/
theorem wittMutationRemainderMasks_eq_wittStandardRemainderMasks {n : ℕ}
    (x : BitString n) :
    wittMutationRemainderMasks x = wittStandardRemainderMasks x := by
  rfl

/-- Aggregate contribution of all non-zero-singleton masks to parameterized Witt drift. -/
noncomputable def wittMutationRemainderContribution {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) (x : BitString n) : ℝ :=
  ∑ mask ∈ wittMutationRemainderMasks x,
    mutationMaskWeight p mask *
      (wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask))

/-- Exact decomposition into the singleton term and one non-singleton remainder. -/
theorem wittMutationLinear_drift_eq_singleton_add_remainder
    {n : ℕ} {p : ℝ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (x : BitString n) :
    driftAt (onePlusOneTransition p (linearFitness w))
        (wittMutationLinearPotential p w) x =
      linearSingletonRate n p * wittMutationLinearPotential p w x +
        wittMutationRemainderContribution p w x := by
  rw [wittMutationLinear_drift_eq_mask_sum]
  let F : MutationMask n → ℝ := fun mask =>
    mutationMaskWeight p mask *
      (wittMutationLinearPotential p w x -
        wittMutationLinearPotential p w
          (selectedAfterMask (linearFitness w) x mask))
  change (∑ mask : MutationMask n, F mask) =
    linearSingletonRate n p * wittMutationLinearPotential p w x +
      wittMutationRemainderContribution p w x
  have hsubset : zeroSingletonMasks x ⊆
      (Finset.univ : Finset (MutationMask n)) := Finset.subset_univ _
  have hsplit := Finset.sum_sdiff (f := F) hsubset
  have hsum :
      (∑ mask : MutationMask n, F mask) =
        (∑ mask ∈ zeroSingletonMasks x, F mask) +
          (∑ mask ∈ wittMutationRemainderMasks x, F mask) := by
    change (∑ mask : MutationMask n, F mask) =
      (∑ mask ∈ zeroSingletonMasks x, F mask) +
        (∑ mask ∈ ((Finset.univ : Finset (MutationMask n)) \ zeroSingletonMasks x),
          F mask)
    simpa only [add_comm] using hsplit.symm
  calc
    (∑ mask : MutationMask n, F mask) =
        (∑ mask ∈ zeroSingletonMasks x, F mask) +
          (∑ mask ∈ wittMutationRemainderMasks x, F mask) := hsum
    _ = linearSingletonRate n p * wittMutationLinearPotential p w x +
        wittMutationRemainderContribution p w x := by
      have hsingle :
          (∑ mask ∈ zeroSingletonMasks x, F mask) =
            linearSingletonRate n p * wittMutationLinearPotential p w x := by
        simpa [F] using
          (wittMutation_zeroSingleton_contribution_eq (p := p) w hw x)
      rw [hsingle]
      rfl

/-- The general-rate non-singleton certificate left for the C2/C3 analysis. -/
def HasWittMutationRemainderNonnegativity {n : ℕ}
    (p : ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ x : BitString n, 0 ≤ wittMutationRemainderContribution p w x

/-- Nonnegative non-singleton remainder gives multiplicative drift at the exact
singleton mutation rate. -/
theorem linearSingletonRate_mul_wittMutationPotential_le_drift_of_remainder_nonnegative
    {n : ℕ} {p : ℝ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hrem : HasWittMutationRemainderNonnegativity p w)
    (x : BitString n) :
    linearSingletonRate n p * wittMutationLinearPotential p w x ≤
      driftAt (onePlusOneTransition p (linearFitness w))
        (wittMutationLinearPotential p w) x := by
  rw [wittMutationLinear_drift_eq_singleton_add_remainder w hw x]
  have hrest := hrem x
  linarith

/-- The same reduction packaged in the generic multiplicative-drift interface. -/
theorem wittMutation_hasMultiplicativeDriftLowerBound_of_remainder_nonnegative
    {n : ℕ} {p : ℝ}
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w)
    (hrem : HasWittMutationRemainderNonnegativity p w) :
    HasMultiplicativeDriftLowerBound
      (onePlusOneTransition p (linearFitness w))
      (wittMutationLinearPotential p w)
      (linearSingletonRate n p) := by
  intro x _hx
  exact linearSingletonRate_mul_wittMutationPotential_le_drift_of_remainder_nonnegative
    w hw hrem x

/-! ### Exact compatibility with the compiler-promoted Stage-31 remainder -/

/-- At standard mutation, the parameterized remainder contribution is exactly the
Stage-31 standard-potential remainder. -/
theorem wittMutationRemainderContribution_standardMutationRate_eq_wittStandard
    {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → ℝ) (x : BitString n) :
    wittMutationRemainderContribution (standardMutationRate n) w x =
      wittStandardRemainderContribution (standardMutationRate n) w x := by
  unfold wittMutationRemainderContribution wittStandardRemainderContribution
  rw [wittMutationRemainderMasks_eq_wittStandardRemainderMasks]
  apply Finset.sum_congr rfl
  intro mask hmask
  rw [wittMutationLinearPotential_standardMutationRate_eq_wittStandardLinearPotential
      hn w x,
    wittMutationLinearPotential_standardMutationRate_eq_wittStandardLinearPotential
      hn w (selectedAfterMask (linearFitness w) x mask)]

/-- At `p = 1/n`, the new remainder certificate is equivalent to the promoted Stage-31
certificate. -/
theorem hasWittMutationRemainderNonnegativity_standardMutationRate_iff
    {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) :
    HasWittMutationRemainderNonnegativity (standardMutationRate n) w ↔
      HasWittStandardRemainderNonnegativity w := by
  constructor
  · intro h x
    rw [← wittMutationRemainderContribution_standardMutationRate_eq_wittStandard hn w x]
    exact h x
  · intro h x
    rw [wittMutationRemainderContribution_standardMutationRate_eq_wittStandard hn w x]
    exact h x


open StaticUnaryUnbiasedMutation

private theorem independentBit_source_gammaBase {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (alpha : ℝ) :
    let law := independentBitLaw (n := n) p hp0.le hp1.le
    let s := (1 - p) ^ (n - 1)
    law.correctedGammaBase (alpha * s) = 1 + alpha * p / s := by
  dsimp only
  unfold correctedGammaBase correctedPenaltyRatio
  rw [proposed_independentBitLaw_meanRadius_eq_n_mul_p,
    independentBitLaw_secondFactorialRadiusMoment, independentBitLaw_oneBitMass]
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hNm : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hs : (1 - p) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hp1))
  field_simp [hN, hNm, hp0.ne', hs]

private theorem adaptive_eq_corrected {n : ℕ} (hn : 2 ≤ n) {p alpha : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (w : Fin n → ℝ) (hw : PositiveLinearWeights w) :
    wittAdaptivePotentialWeight p alpha w =
      (independentBitLaw (n := n) p hp0.le hp1.le).correctedPotentialWeight
        (alpha * (1 - p) ^ (n - 1)) w := by
  classical
  let law := independentBitLaw (n := n) p hp0.le hp1.le
  let a : ℝ := alpha * (1 - p) ^ (n - 1)
  let B : ℝ := 1 + alpha * p / (1 - p) ^ (n - 1)
  let G : Fin n → ℝ := fun j => B ^ (n - 1 - j.val)
  have hGamma (j : Fin n) : law.correctedGammaWeight a j = G j := by
    unfold correctedGammaWeight
    rw [independentBit_source_gammaBase hn hp0 hp1 alpha]
  funext i
  let S := Finset.univ.filter (fun j : Fin n => i ≤ j)
  have hS : S.Nonempty := ⟨i, by simp [S]⟩
  let rho : ℝ := S.inf' hS (fun j => G j / w j)
  change w i * rho = law.correctedPotentialWeight a w i
  have hbelow (j : Fin n) (hij : i ≤ j) : w i * rho ≤ G j * (w i / w j) := by
    have hh : rho ≤ G j / w j := Finset.inf'_le _ (by simp [S, hij])
    calc
      _ ≤ w i * (G j / w j) := mul_le_mul_of_nonneg_left hh (hw i).le
      _ = _ := by ring
  apply le_antisymm
  · let k := law.correctedAnchor a w i
    calc
      _ ≤ G k * (w i / w k) := hbelow k (law.correctedAnchor_ge a w i)
      _ = _ := by rw [law.correctedPotentialWeight_eq_anchor_formula]; rw [hGamma]
  · have hlo : law.correctedPotentialWeight a w i / w i ≤ rho := by
      apply Finset.le_inf'
      intro j hj
      have hij : i ≤ j := by simpa [S] using hj
      have hh := law.correctedPotentialWeight_le_clipCandidate a w i j hij
      unfold correctedClipCandidate at hh
      rw [hGamma] at hh
      apply (div_le_iff₀ (hw i)).2
      calc
        _ ≤ G j * (w i / w j) := hh
        _ = _ := by ring
    have hh := (div_le_iff₀ (hw i)).1 hlo
    simpa only [mul_comm] using hh

private theorem independentBit_pivotRightLoss_le_pairSum {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : Fin n → ℝ) (x : BitString n)
    (i : Fin n) (hi : x i = false) (g : Fin n → ℝ) (hg : ∀ j, 0 ≤ g j) (k : Fin n) :
    let law := independentBitLaw (n := n) p hp0 hp1
    law.acceptedRightWeightedLoss (acceptedLeftmostZeroEvent w x i) g x k ≤
      p ^ 2 * (∑ j ∈ acceptedRightRegion x k, g j) := by
  classical
  let law := independentBitLaw (n := n) p hp0 hp1
  change law.acceptedRightWeightedLoss (acceptedLeftmostZeroEvent w x i) g x k ≤
    p ^ 2 * (∑ j ∈ acceptedRightRegion x k, g j)
  rw [law.acceptedRightWeightedLoss_eq_sum_secondCoordinateSlice_mass]
  calc
    _ ≤ ∑ j ∈ acceptedRightRegion x k, g j * p ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have htrue : x j = true := ((mem_acceptedRightRegion_iff x k j).1 hj).1
      have hij : i ≠ j := by intro h; subst j; rw [hi] at htrue; contradiction
      have hslice := law.secondCoordinateSlice_mass_le_pairFlipMass
        (acceptedLeftmostZeroEvent w x i) i j
        (fun M hM => acceptedLeftmostZeroEvent_supports_pivot w x i M hM)
      have hpair : law.pairFlipMass i j = p ^ 2 := independentBitLaw_pairFlipMass p hp0 hp1 i j hij
      exact mul_le_mul_of_nonneg_left (hslice.trans_eq hpair) (hg j)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Actual multiplicative drift of the source adaptive potential for every
interior mutation rate; the accepted right-loss estimate uses unconditional pairs. -/
theorem wittAdaptivePotential_drift_lower {n : ℕ} (hn : 2 ≤ n)
    {p alpha : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 1 < alpha)
    (w : Fin n → ℝ) (hw : PositiveLinearWeights w) (hm : NonincreasingLinearWeights w)
    (x : BitString n) :
    p * (1 - p) ^ (n - 1) * (1 - 1 / alpha) *
      linearErrorPotential (wittAdaptivePotentialWeight p alpha w) x ≤
    driftAt (onePlusOneTransition p (linearFitness w))
      (linearErrorPotential (wittAdaptivePotentialWeight p alpha w)) x := by
  classical
  let law := independentBitLaw (n := n) p hp0.le hp1.le
  let s : ℝ := (1 - p) ^ (n - 1)
  let a : ℝ := alpha * s
  let c : ℝ := p * s
  let g : Fin n → ℝ := law.correctedPotentialWeight a w
  have hs : 0 < s := pow_pos (sub_pos.mpr hp1) _
  have halpha : 0 < alpha := lt_trans zero_lt_one ha
  have ha0 : 0 ≤ a := (mul_pos halpha hs).le
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsingle : law.oneBitMass / (n : ℝ) = c := by
    change (independentBitLaw (n := n) p hp0.le hp1.le).oneBitMass / (n : ℝ) = c
    rw [independentBitLaw_oneBitMass]
    dsimp only [c, s]
    field_simp [hN]
  have hbase : law.correctedGammaBase a = 1 + alpha * p / s :=
    independentBit_source_gammaBase hn hp0 hp1 alpha
  have hg : ∀ j, 0 ≤ g j := fun j => law.correctedPotentialWeight_nonneg ha0 w hw hm j
  have hpivot (i : Fin n) (hi : x i = false) :
      c * (1 - 1 / alpha) * g i ≤ law.acceptedEventWeightedPotentialDrop
        (acceptedLeftmostZeroEvent w x i) w g x := by
    let k := law.correctedAnchor a w i
    have hleft := law.singletonRate_mul_correctedWeight_le_acceptedLeftWeightedContribution
      (alpha := a) ha0 w hw hm x i hi
    rw [hsingle] at hleft
    have htail := law.correctedGammaTail_mul_base_sub_one a k
    rw [hbase] at htail
    have he : (1 + alpha * p / s) - 1 = alpha * p / s := by ring
    rw [he] at htail
    have hidentity : p ^ 2 * law.correctedGammaTail a k =
        (p * s / alpha) * (law.correctedGammaWeight a k - 1) := by
      rw [← htail]
      field_simp [hs.ne', halpha.ne']
    have hsum := law.acceptedRightRegion_correctedWeight_sum_le_correctedGammaTail
      (alpha := a) ha0 w hw x k
    have hcap := law.correctedGammaWeight_anchor_le_correctedPotentialWeight ha0 w hw hm i
    change law.correctedGammaWeight a k ≤ g i at hcap
    have hright : law.acceptedRightWeightedLoss (acceptedLeftmostZeroEvent w x i) g x k ≤
        c * g i / alpha := by
      calc
        _ ≤ p ^ 2 * (∑ j ∈ acceptedRightRegion x k, g j) :=
          independentBit_pivotRightLoss_le_pairSum hp0.le hp1.le w x i hi g hg k
        _ ≤ p ^ 2 * law.correctedGammaTail a k := mul_le_mul_of_nonneg_left hsum (sq_nonneg p)
        _ = (p * s / alpha) * (law.correctedGammaWeight a k - 1) := hidentity
        _ ≤ (p * s / alpha) * g i :=
          mul_le_mul_of_nonneg_left (by linarith only [hcap]) (by positivity)
        _ = _ := by dsimp only [c]; ring
    have hdecomp := law.acceptedLeftmostZeroEvent_weightedPotentialDrop_eq_left_add_right w g x i k
    rw [law.acceptedRightWeightedContribution_eq_neg] at hdecomp
    calc
      _ = c * g i - c * g i / alpha := by ring
      _ ≤ law.acceptedLeftWeightedContribution (acceptedLeftmostZeroEvent w x i) g x k -
          law.acceptedRightWeightedLoss (acceptedLeftmostZeroEvent w x i) g x k := sub_le_sub hleft hright
      _ = _ := by linarith only [hdecomp]
  have haggregate : c * (1 - 1 / alpha) * linearErrorPotential g x ≤
      law.acceptedEventWeightedPotentialDrop Finset.univ w g x := by
    calc
      _ = ∑ i ∈ zeroPositions x, c * (1 - 1 / alpha) * g i := by
        rw [linearErrorPotential_eq_sum_zeroPositions]
        simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ zeroPositions x, law.acceptedEventWeightedPotentialDrop
          (acceptedLeftmostZeroEvent w x i) w g x := by
        apply Finset.sum_le_sum
        intro i hi
        exact hpivot i ((mem_zeroPositions x i).mp hi)
      _ = _ := (law.acceptedEventWeightedPotentialDrop_univ_eq_sum_pivots w g hw x).symm
  have hdrift : driftAt (onePlusOneTransition p (linearFitness w))
      (linearErrorPotential g) x = law.acceptedEventWeightedPotentialDrop Finset.univ w g x := by
    have hh := law.correctedLinearPotential_drift_eq_acceptedEventWeightedPotentialDrop_univ a w x
    change driftAt (law.transition (linearFitness w)) (linearErrorPotential g) x =
      law.acceptedEventWeightedPotentialDrop Finset.univ w g x at hh
    have ht : law.transition (linearFitness w) = onePlusOneTransition p (linearFitness w) :=
      independentBitLaw_transition_eq_onePlusOneTransition p hp0.le hp1.le (linearFitness w)
    rwa [ht] at hh
  have hsource : wittAdaptivePotentialWeight p alpha w = g :=
    adaptive_eq_corrected (alpha := alpha) hn hp0 hp1 w hw
  rw [hsource]
  change c * (1 - 1 / alpha) * linearErrorPotential g x ≤
    driftAt (onePlusOneTransition p (linearFitness w)) (linearErrorPotential g) x
  exact haggregate.trans_eq hdrift.symm

end ECRuntime
