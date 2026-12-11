import ECRuntime.LeadingOnesPerLevelExitOptimality
import ECRuntime.AdaptiveLeadingOnesScheduleExitComparison
import ECRuntime.AdaptiveLeadingOnesOptimalPositiveLevelRate
import ECRuntime.AdaptiveLeadingOnesOptimalResidenceClosedForm
import ECRuntime.ConstantExitRuntime
import ECRuntime.GenericTargetRuntimeAntitonicity
import ECRuntime.LeadingOnesSymmetry
import Mathlib

open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable
namespace ECRuntime

/-- Fix the level-zero rate (which has only a boundary minimizer), and
choose the exit-optimal rate 1/(j+1) at every positive LeadingOnes level. -/
noncomputable def proposed_leadingOnes_referenceOptimalRate (base : Real)
    (j : Nat) : Real :=
  if j = 0 then base else 1 / ((j + 1 : Nat) : Real)

/-- For fixed level-zero rate, the reciprocal positive-level schedule
minimizes the actual uniform-start expected runtime (not merely a surrogate).
The j=0 condition prevents the false assertion of an interior global
minimizer at level zero. -/
theorem proposed_leadingOnes_referenceOptimal_uniformRuntime_minimal
    (n : Nat) [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)]
    (base : Real) (hbase0 : 0 < base) (hbase1 : base < 1)
    (rate : Nat → Real)
    (hinterior : ∀ j : Nat, j ≤ n → 0 < rate j ∧ rate j < 1)
    (hfirst : rate 0 = base) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup
          (leadingOnesAdaptiveTransition (proposed_leadingOnes_referenceOptimalRate base))
          (leadingOnesTarget n) x) ≤
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition rate)
          (leadingOnesTarget n) x) := by
  classical
  have hopt : ∀ j : Nat, j ≤ n →
      0 < proposed_leadingOnes_referenceOptimalRate base j ∧
      proposed_leadingOnes_referenceOptimalRate base j < 1 := by
    intro j _hj
    by_cases hj0 : j = 0
    · subst j
      simpa [proposed_leadingOnes_referenceOptimalRate] using
        (show 0 < base ∧ base < 1 from ⟨hbase0, hbase1⟩)
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      simpa only [proposed_leadingOnes_referenceOptimalRate, if_neg hj0,
        leadingOnesLocallyOptimalSchedule, one_div] using
        (proposed_leadingOnesAdaptive_optimalPositiveLevelRate_strict j hjpos)
  have hexit : ∀ i : Fin n,
      rate i.val * (1 - rate i.val) ^ i.val ≤
      proposed_leadingOnes_referenceOptimalRate base i.val *
        (1 - proposed_leadingOnes_referenceOptimalRate base i.val) ^ i.val := by
    intro i
    by_cases hi0 : i.val = 0
    · -- The original `simp only` did not rewrite `rate 0` by `hfirst`.
      -- Normalize both sides to the same level-zero mass before reflexivity.
      simp [hi0, hfirst, proposed_leadingOnes_referenceOptimalRate]
    · have hiPos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hbound := proposed_leadingOnes_levelExitMass_le_optimal
        i.val hiPos (rate i.val)
        (hinterior i.val i.isLt.le).1.le
        (hinterior i.val i.isLt.le).2.le
      simpa only [proposed_leadingOnes_referenceOptimalRate, if_neg hi0]
        using hbound
  exact proposed_leadingOnesAdaptive_uniformRuntime_antitone_exitMass
    n rate (proposed_leadingOnes_referenceOptimalRate base)
    hinterior hopt hexit

/-- Every level of the reciprocal schedule has a positive exit hazard,
including mutation rate one at level zero. -/
theorem leadingOnesAdaptive_locallyOptimal_exitMass_pos (j : ℕ) :
    0 < leadingOnesLocallyOptimalSchedule j *
      (1 - leadingOnesLocallyOptimalSchedule j) ^ j := by
  by_cases hj : j = 0
  · simp [hj, leadingOnesLocallyOptimalSchedule]
  · obtain ⟨hp, hlt⟩ :=
      proposed_leadingOnesAdaptive_optimalPositiveLevelRate_strict j (Nat.pos_of_ne_zero hj)
    exact mul_pos hp (pow_pos (sub_pos.mpr hlt) j)

/-- The genuine uniform-start expected runtime of the optimal reciprocal
schedule, including `p₀=1`, equals its explicit finite half-residence sum. -/
theorem leadingOnesAdaptive_optimal_uniformRuntime_eq_halfSum
    (n : ℕ) [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)] :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin n,
        (((i.val + 1 : ℕ) : ℝ) ^ (i.val + 1) / (i.val : ℝ) ^ i.val)) := by
  classical
  have hrate : ∀ j : ℕ, j ≤ n →
      0 ≤ leadingOnesLocallyOptimalSchedule j ∧ leadingOnesLocallyOptimalSchedule j ≤ 1 := by
    intro j _
    exact ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
      (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩
  rw [leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass
    n leadingOnesLocallyOptimalSchedule hrate
    (fun j _ => leadingOnesAdaptive_locallyOptimal_exitMass_pos j)]
  have hnonneg (i : Fin n) :
      0 ≤ (1 / 2 : ℝ) *
        (((i.val + 1 : ℕ) : ℝ) ^ (i.val + 1) / (i.val : ℝ) ^ i.val) := by positivity
  calc
    (∑ i : Fin n, (1 / 2 : ENNReal) * ENNReal.ofReal
      ((leadingOnesLocallyOptimalSchedule i.val *
        (1 - leadingOnesLocallyOptimalSchedule i.val) ^ i.val)⁻¹)) =
        ∑ i : Fin n, ENNReal.ofReal ((1 / 2 : ℝ) *
          (((i.val + 1 : ℕ) : ℝ) ^ (i.val + 1) / (i.val : ℝ) ^ i.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [proposed_leadingOnesAdaptive_optimalResidence_closedForm]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [show (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) from
        (by simpa only [one_div] using ENNReal_ofReal_half.symm)]
    _ = ENNReal.ofReal (∑ i : Fin n, (1 / 2 : ℝ) *
          (((i.val + 1 : ℕ) : ℝ) ^ (i.val + 1) / (i.val : ℝ) ^ i.val)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)).symm
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin n,
          (((i.val + 1 : ℕ) : ℝ) ^ (i.val + 1) / (i.val : ℝ) ^ i.val)) := by
      rw [Finset.mul_sum]

/-- A zero nonterminal exit hazard makes the uniform optimization mean infinite:
uniform initialization assigns positive mass to a state trapped at that level. -/
private theorem leadingOnesAdaptive_uniformRuntime_eq_top_of_zero_exitMass
    {n : ℕ} (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (i : Fin n)
    (hzero : rate i.val * (1 - rate i.val) ^ i.val = 0) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition rate)
          (leadingOnesTarget n) x) = ⊤ := by
  classical
  let P : TransitionMatrix (BitString n) := leadingOnesAdaptiveTransition rate
  have hP : IsStochastic P :=
    proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  let x : BitString n := fun j => decide (j.val < i.val)
  have hxlevel : leadingOnes x = i.val := by
    apply leadingOnes_eq_of_prefix_true_bit_false x i
    · intro j hj
      exact decide_eq_true hj
    · simp [x]
  let L : Set (BitString n) := {y | leadingOnes y = i.val}
  have hsurvival (t : ℕ) : finiteLevelSurvival P L t x = 1 := by
    simpa only [P, L, hzero, sub_zero, one_pow] using
      (proposed_leadingOnesAdaptive_exactLevel_survival rate hrate i t x hxlevel)
  have hclosed : runtimeSup P Lᶜ x = ⊤ := by
    rw [candidate_runtimeSup_eq_survival_tsum P Lᶜ hP x]
    simp only [compl_compl]
    simp_rw [hsurvival]
    simp only [ENNReal.ofReal_one]
    simp
  have hsubset : leadingOnesTarget n ⊆ Lᶜ := by
    intro y hy hyL
    have hy' : y = allOnes n := hy
    change leadingOnes y = i.val at hyL
    rw [hy', leadingOnes_allOnes] at hyL
    have hi := i.isLt
    omega
  have hcomparison := proposed_runtimeSup_antitone_target
    P hP (leadingOnesTarget n) Lᶜ hsubset x
  rw [hclosed] at hcomparison
  have hxruntime : runtimeSup P (leadingOnesTarget n) x = ⊤ :=
    top_unique hcomparison
  have hsum : (∑ y : BitString n, runtimeSup P (leadingOnesTarget n) y) = ⊤ := by
    apply ENNReal.sum_eq_top.mpr
    exact ⟨x, Finset.mem_univ x, hxruntime⟩
  change ((Fintype.card (BitString n) : ENNReal)⁻¹) *
    (∑ y : BitString n, runtimeSup P (leadingOnesTarget n) y) = ⊤
  rw [hsum]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

/-- The reciprocal adaptive mutation schedule minimizes genuine uniform-start
expected runtime among all admissible stationary score-dependent schedules.
Degenerate competitors are included, with infinite means retained in `ENNReal`. -/
theorem leadingOnesAdaptive_locallyOptimal_uniformRuntime_minimal
    (n : ℕ) (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition leadingOnesLocallyOptimalSchedule)
          (leadingOnesTarget n) x) ≤
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
      (∑ x : BitString n,
        runtimeSup (leadingOnesAdaptiveTransition rate)
          (leadingOnesTarget n) x) := by
  classical
  by_cases hpositive : ∀ j : ℕ, j < n → 0 < rate j * (1 - rate j) ^ j
  · have hopt : ∀ j : ℕ, j ≤ n →
        0 ≤ leadingOnesLocallyOptimalSchedule j ∧
          leadingOnesLocallyOptimalSchedule j ≤ 1 := by
      intro j _hj
      exact ⟨(proposed_leadingOnesAdaptive_localSchedule_admissible j).1.le,
        (proposed_leadingOnesAdaptive_localSchedule_admissible j).2⟩
    rw [leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass
      n leadingOnesLocallyOptimalSchedule hopt
      (fun j _hj => leadingOnesAdaptive_locallyOptimal_exitMass_pos j),
      leadingOnesAdaptive_uniformRuntime_eq_halfExitSum_of_pos_exitMass
        n rate hrate hpositive]
    apply Finset.sum_le_sum
    intro i _hi
    have hlocal : rate i.val * (1 - rate i.val) ^ i.val ≤
        leadingOnesLocallyOptimalSchedule i.val *
          (1 - leadingOnesLocallyOptimalSchedule i.val) ^ i.val := by
      simpa only [leadingOnesLocallyOptimalSchedule] using
        (proposed_leadingOnesAdaptive_localExitOptimality i.val (rate i.val)
          (hrate i.val i.isLt.le).1 (hrate i.val i.isLt.le).2)
    have hinv :
        (leadingOnesLocallyOptimalSchedule i.val *
          (1 - leadingOnesLocallyOptimalSchedule i.val) ^ i.val)⁻¹ ≤
        (rate i.val * (1 - rate i.val) ^ i.val)⁻¹ :=
      (inv_le_inv₀ (leadingOnesAdaptive_locallyOptimal_exitMass_pos i.val)
        (hpositive i.val i.isLt)).2 hlocal
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hinv)
      (bot_le : (0 : ENNReal) ≤ 1 / 2)
  · push Not at hpositive
    obtain ⟨j, hj, hnonpos⟩ := hpositive
    have hr := hrate j hj.le
    have hnonneg : 0 ≤ rate j * (1 - rate j) ^ j :=
      mul_nonneg hr.1 (pow_nonneg (sub_nonneg.mpr hr.2) j)
    have hzero : rate j * (1 - rate j) ^ j = 0 := le_antisymm hnonpos hnonneg
    have htop := leadingOnesAdaptive_uniformRuntime_eq_top_of_zero_exitMass
      rate hrate ⟨j, hj⟩ hzero
    rw [htop]
    exact le_top

end ECRuntime
