import ECRuntime.AdaptiveLeadingOnesScoreFiberEntry
import ECRuntime.AdaptiveLeadingOnesFirstEntryResidenceTsum
import ECRuntime.AdaptiveLeadingOnesCountableOccupationBridge
import ECRuntime.AdaptiveLeadingOnesFiniteLevelOccupationPartition
import ECRuntime.AdaptiveLeadingOnesFirstVisitMassCountablePartition
import ECRuntime.AdaptiveLeadingOnesAEScoreMonotone
import ECRuntime.ENNRealTimeLevelTsumInterchange
import ECRuntime.UnrestrictedRuntime

open scoped BigOperators ENNReal
open MeasureTheory
namespace ECRuntime

/-! P01 source Theorem2: actual remaining runtime averaged over a uniformly
conditioned initial score. The initial level receives full residence weight. -/

private theorem scoreFiber_entry_self {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (x : BitString n) (i : Fin n) (hx : leadingOnes x = i.val) :
    (∑' t : ℕ, transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
      (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x
      (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x i t)) = 1 := by
  rw [← proposed_leadingOnesAdaptive_everVisitMeasure_eq_firstVisitTsum n rate hrate x i]
  have he : {path : ℕ → BitString n |
      ∃ t : ℕ, leadingOnes (transitionTrajectoryState x path t) = i.val} = Set.univ := by
    ext path
    constructor
    · intro _; trivial
    · intro _; exact ⟨0, by simpa only [transitionTrajectoryState_zero] using hx⟩
  rw [he]
  exact measure_univ

private theorem scoreFiber_entry_below {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (x : BitString n) (i : Fin n) (hi : i.val < leadingOnes x) :
    (∑' t : ℕ, transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
      (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x
      (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x i t)) = 0 := by
  rw [← proposed_leadingOnesAdaptive_everVisitMeasure_eq_firstVisitTsum n rate hrate x i]
  have he : {path : ℕ → BitString n |
      ∃ t : ℕ, leadingOnes (transitionTrajectoryState x path t) = i.val} =ᵐ[
        transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
          (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x]
      (∅ : Set (ℕ → BitString n)) := by
    filter_upwards [proposed_leadingOnesAdaptive_ae_scoreMonotone rate hrate x] with path hm
    apply propext
    change (∃ t : ℕ, leadingOnes (transitionTrajectoryState x path t) = i.val) ↔ False
    constructor
    · rintro ⟨t, ht⟩
      have hlo := hm (Nat.zero_le t)
      simp only [transitionTrajectoryState_zero] at hlo
      omega
    · intro h; exact h.elim
  rw [measure_congr he, measure_empty]

/-- Actual expected optimization time under uniform initialization conditioned
on a nonterminal score. Source Theorem2 in score indexing: full initial-level
residence and half residence at every later level, with no suffix-law premise. -/
theorem leadingOnesAdaptive_scoreFiber_runtime_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (hexit : ∀ j : ℕ, j < n → 0 < rate j * (1 - rate j) ^ j)
    (ell : ℕ) (hell : ell < n) :
    ((Fintype.card {x : BitString n // leadingOnes x = ell} : ENNReal)⁻¹) *
      (∑ x : {x : BitString n // leadingOnes x = ell},
        runtimeSup (leadingOnesAdaptiveTransition rate) (leadingOnesTarget n) x.val) =
      ENNReal.ofReal ((rate ell * (1 - rate ell) ^ ell)⁻¹ +
        ∑ r : Fin n, if ell < r.val then (2 * (rate r.val * (1 - rate r.val) ^ r.val))⁻¹ else 0) := by
  classical
  let F := {x : BitString n // leadingOnes x = ell}
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  let q : ℕ → ℝ := fun j => rate j * (1 - rate j) ^ j
  let R : Fin n → ENNReal := fun r => ENNReal.ofReal ((q r.val)⁻¹)
  let entry : BitString n → Fin n → ENNReal := fun x r => ∑' t : ℕ,
    transitionTrajectoryMeasure P hP x (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x r t)
  let c : ENNReal := (Fintype.card F : ENNReal)⁻¹
  let l : Fin n := ⟨ell, hell⟩
  let witness : BitString n := fun j => decide (j.val < ell)
  have hwitness : leadingOnes witness = ell := by
    apply leadingOnes_eq_of_prefix_true_bit_false witness l
    · intro j hj; simpa [witness, l] using hj
    · simp [witness, l]
  letI : Nonempty F := ⟨⟨witness, hwitness⟩⟩
  have hcard0 : (Fintype.card F : ENNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  have hcardTop : (Fintype.card F : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnormalize (a : ENNReal) : c * (∑ _x : F, a) = a := by
    rw [Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul]
    change (Fintype.card F : ENNReal)⁻¹ * ((Fintype.card F : ENNReal) * a) = a
    rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcardTop, one_mul]
  have hentry (r : Fin n) : c * (∑ x : F, entry x.val r) =
      if r.val = ell then 1 else if ell < r.val then (1 / 2 : ENNReal) else 0 := by
    by_cases hr : r.val = ell
    · rw [if_pos hr]
      calc
        c * (∑ x : F, entry x.val r) = c * (∑ _x : F, (1 : ENNReal)) := by
          congr 1
          exact Finset.sum_congr rfl (fun x _ => scoreFiber_entry_self rate hrate x.val r
            (x.property.trans hr.symm))
        _ = 1 := hnormalize 1
    · rw [if_neg hr]
      by_cases hlt : ell < r.val
      · rw [if_pos hlt]
        exact leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half rate hrate hexit ell r hlt
      · rw [if_neg hlt]
        calc
          c * (∑ x : F, entry x.val r) = c * (∑ _x : F, (0 : ENNReal)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            apply scoreFiber_entry_below rate hrate x.val r
            have hx := x.property
            omega
          _ = 0 := by simp
  have hstate (x : BitString n) : runtimeSup P (leadingOnesTarget n) x =
      ∑ r : Fin n, entry x r * R r := by
    rw [runtimeSup_eq_lintegral_transitionTrajectoryFirstHittingTime P (leadingOnesTarget n) hP x,
      proposed_leadingOnesAdaptive_fixedInitial_runtime_eq_nonoptimalOccupation n rate hrate x]
    calc
      (∑' t : ℕ, transitionTrajectoryMeasure P hP x
        {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState x path t) < n}) =
          ∑' t : ℕ, ∑ r : Fin n, transitionTrajectoryMeasure P hP x
            {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState x path t) = r.val} :=
        tsum_congr (fun t => proposed_leadingOnesAdaptive_nonoptimalMass_eq_sumExactLevels n rate hrate x t)
      _ = ∑ r : Fin n, ∑' t : ℕ, transitionTrajectoryMeasure P hP x
          {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState x path t) = r.val} :=
        proposed_ennreal_timeLevel_sum_swap _
      _ = ∑ r : Fin n, entry x r * R r := Finset.sum_congr rfl (fun r _ =>
        leadingOnesAdaptive_fixedStartLevelOccupation_eq_firstVisitMass_mul_residence
          n rate hrate x r (hexit r.val r.isLt))
  have havg : c * (∑ x : F, runtimeSup P (leadingOnesTarget n) x.val) =
      ∑ r : Fin n, (if r.val = ell then 1 else if ell < r.val then (1 / 2 : ENNReal) else 0) * R r := by
    calc
      _ = c * (∑ x : F, ∑ r : Fin n, entry x.val r * R r) := by
        congr 1
        exact Finset.sum_congr rfl (fun x _ => hstate x.val)
      _ = ∑ r : Fin n, (c * (∑ x : F, entry x.val r)) * R r := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_mul, ← mul_assoc]
      _ = _ := by apply Finset.sum_congr rfl; intro r _; rw [hentry r]
  have hsplit (r : Fin n) :
      (if r.val = ell then 1 else if ell < r.val then (1 / 2 : ENNReal) else 0) * R r =
        (if r = l then R l else 0) + (if ell < r.val then (1 / 2 : ENNReal) * R r else 0) := by
    by_cases hr : r = l
    · subst r; simp [l]
    · have hval : r.val ≠ ell := fun hv => hr (Fin.ext hv)
      by_cases hlt : ell < r.val <;> simp [hr, hval, hlt]
  have havg' : c * (∑ x : F, runtimeSup P (leadingOnesTarget n) x.val) =
      R l + ∑ r : Fin n, if ell < r.val then (1 / 2 : ENNReal) * R r else 0 := by
    rw [havg]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  let H : Fin n → ℝ := fun r => if ell < r.val then (2 * q r.val)⁻¹ else 0
  have hq (r : Fin n) : 0 < q r.val := hexit r.val r.isLt
  have hH (r : Fin n) : 0 ≤ H r := by
    dsimp only [H]
    split_ifs
    · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (hq r).le)
    · exact le_rfl
  have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    simpa only [one_div] using ENNReal_ofReal_half.symm
  have hscalar (r : Fin n) : (1 / 2 : ℝ) * (q r.val)⁻¹ = (2 * q r.val)⁻¹ := by
    rw [mul_inv_rev]; ring
  have htail (r : Fin n) : (if ell < r.val then (1 / 2 : ENNReal) * R r else 0) =
      ENNReal.ofReal (H r) := by
    by_cases hlt : ell < r.val
    · simp only [H, hlt, if_true]
      change (1 / 2 : ENNReal) * ENNReal.ofReal ((q r.val)⁻¹) = ENNReal.ofReal ((2 * q r.val)⁻¹)
      rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hscalar r]
    · simp [H, hlt]
  change c * (∑ x : F, runtimeSup P (leadingOnesTarget n) x.val) =
    ENNReal.ofReal ((q ell)⁻¹ + ∑ r : Fin n, H r)
  rw [havg']
  calc
    R l + (∑ r : Fin n, if ell < r.val then (1 / 2 : ENNReal) * R r else 0) =
        ENNReal.ofReal ((q ell)⁻¹) + ∑ r : Fin n, ENNReal.ofReal (H r) := by
      congr 1
      exact Finset.sum_congr rfl (fun r _ => htail r)
    _ = ENNReal.ofReal ((q ell)⁻¹) + ENNReal.ofReal (∑ r : Fin n, H r) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hH r)]
    _ = ENNReal.ofReal ((q ell)⁻¹ + ∑ r : Fin n, H r) := by
      symm
      exact ENNReal.ofReal_add (inv_nonneg.mpr (hexit ell hell).le) (Finset.sum_nonneg (fun r _ => hH r))

end ECRuntime
