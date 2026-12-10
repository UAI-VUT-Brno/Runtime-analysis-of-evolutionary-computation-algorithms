import ECRuntime.AdaptiveLeadingOnesFiniteTrajectoryFlip
import ECRuntime.AdaptiveLeadingOnesFirstCrossingNormalization
import ECRuntime.AdaptiveLeadingOnesFirstVisitExactCrossingCylinder
import ECRuntime.GenericFiniteCylinderMarginal

open scoped BigOperators ENNReal Classical
open MeasureTheory
namespace ECRuntime

/-! P01: actual later-level entry under uniform initialization conditioned on
an exact score. This is a fiber average, not a pointwise initial-state claim. -/

private theorem scoreFiber_finiteCrossing_parity {n t : ℕ} (rate : ℕ → ℝ)
    (ell : ℕ) (r : Fin n) (hell : ell < r.val) :
    (∑ x : {x : BitString n // leadingOnes x = ell}, ∑ path : FiniteTrajectory (BitString n) t,
      if leadingOnesFirstCrossingExact r (x.val, path) then
        ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x.val path) else 0) =
    (∑ x : {x : BitString n // leadingOnes x = ell}, ∑ path : FiniteTrajectory (BitString n) t,
      if leadingOnesFirstCrossingSkip r (x.val, path) then
        ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x.val path) else 0) := by
  classical
  let F := {x : BitString n // leadingOnes x = ell}
  have hfiber (x : BitString n) (hx : leadingOnes x = ell) :
      leadingOnes (leadingOnesCoordinateFlip r x) = ell :=
    (leadingOnes_coordinateFlip_eq_of_lt x r (by omega)).trans hx
  let flip : F × FiniteTrajectory (BitString n) t → F × FiniteTrajectory (BitString n) t :=
    fun h => (⟨leadingOnesCoordinateFlip r h.1.val, hfiber h.1.val h.1.property⟩,
      leadingOnesFiniteTrajectoryFlip r h.2)
  have hflip : Function.Involutive flip := by
    rintro ⟨x, path⟩
    apply Prod.ext
    · apply Subtype.ext
      exact leadingOnesCoordinateFlip_involutive r x.val
    · exact leadingOnesFiniteTrajectoryFlip_involutive r path
  let e : (F × FiniteTrajectory (BitString n) t) ≃ (F × FiniteTrajectory (BitString n) t) :=
    { toFun := flip, invFun := flip, left_inv := hflip, right_inv := hflip }
  let f (h : F × FiniteTrajectory (BitString n) t) : ENNReal :=
    if leadingOnesFirstCrossingExact r (h.1.val, h.2) then
      ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t h.1.val h.2) else 0
  let g (h : F × FiniteTrajectory (BitString n) t) : ENNReal :=
    if leadingOnesFirstCrossingSkip r (h.1.val, h.2) then
      ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t h.1.val h.2) else 0
  change (∑ x : F, ∑ path, f (x, path)) = ∑ x : F, ∑ path, g (x, path)
  rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type g]
  refine Fintype.sum_equiv e f g ?_
  intro h
  change (if leadingOnesFirstCrossingExact r (h.1.val, h.2) then
    ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t h.1.val h.2) else 0) =
    (if leadingOnesFirstCrossingSkip r (leadingOnesCoordinateFlip r h.1.val,
      leadingOnesFiniteTrajectoryFlip r h.2) then ENNReal.ofReal (finiteTrajectoryWeight
        (leadingOnesAdaptiveTransition rate) t (leadingOnesCoordinateFlip r h.1.val)
        (leadingOnesFiniteTrajectoryFlip r h.2)) else 0)
  have hb : leadingOnesFirstCrossingSkip r (leadingOnesCoordinateFlip r h.1.val,
      leadingOnesFiniteTrajectoryFlip r h.2) ↔ leadingOnesFirstCrossingExact r (h.1.val, h.2) :=
    leadingOnesFirstCrossingSkip_flip_iff_exact r (h.1.val, h.2)
  by_cases hh : leadingOnesFirstCrossingExact r (h.1.val, h.2)
  · rw [if_pos hh, if_pos (hb.mpr hh)]
    congr 1
    exact (proposed_leadingOnesAdaptive_finiteTrajectory_flipWeight rate r t h.1.val h.2 hh.1).symm
  · rw [if_neg hh, if_neg (fun hs => hh (hb.mp hs))]

private theorem scoreFiber_cylinder_eq_finiteSum {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (x : BitString n) (t : ℕ) (S : Set (FiniteTrajectory (BitString n) t)) :
    transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
      (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x (transitionTrajectoryTail t ⁻¹' S) =
    ∑ path : FiniteTrajectory (BitString n) t, if path ∈ S then
      ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x path) else 0 := by
  classical
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  change transitionTrajectoryMeasure P hP x (transitionTrajectoryTail t ⁻¹' S) = _
  rw [proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure P hP x t S
    S.to_countable.measurableSet, finiteTrajectoryMeasure_apply_eq_ofReal_setWeight P hP t x S]
  unfold finiteTrajectorySetWeight
  have hn : ∀ path ∈ (Finset.univ : Finset (FiniteTrajectory (BitString n) t)),
      0 ≤ (if path ∈ S then finiteTrajectoryWeight P t x path else 0) := by
    intro path _
    by_cases hp : path ∈ S
    · simpa [hp] using finiteTrajectoryWeight_nonneg P hP t x path
    · simp [hp]
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  apply Finset.sum_congr rfl
  intro path _
  by_cases hp : path ∈ S <;> simp [hp, P]

/-- Uniform initialization conditioned on an exact lower LeadingOnes score
visits each later nonterminal level with probability one-half. -/
theorem leadingOnesAdaptive_scoreFiber_firstVisitMass_eq_half {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (hexit : ∀ j : ℕ, j < n → 0 < rate j * (1 - rate j) ^ j)
    (ell : ℕ) (r : Fin n) (hell : ell < r.val) :
    ((Fintype.card {x : BitString n // leadingOnes x = ell} : ENNReal)⁻¹) *
      (∑ x : {x : BitString n // leadingOnes x = ell}, ∑' t : ℕ,
        transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
          (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x.val
          (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) = (1 / 2 : ENNReal) := by
  classical
  let F := {x : BitString n // leadingOnes x = ell}
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  let E : ℕ → ENNReal := fun t => ∑ x : F, ∑ path : FiniteTrajectory (BitString n) t,
    if leadingOnesFirstCrossingExact r (x.val, path) then
      ENNReal.ofReal (finiteTrajectoryWeight P t x.val path) else 0
  let S : ℕ → ENNReal := fun t => ∑ x : F, ∑ path : FiniteTrajectory (BitString n) t,
    if leadingOnesFirstCrossingSkip r (x.val, path) then
      ENNReal.ofReal (finiteTrajectoryWeight P t x.val path) else 0
  let C : ℕ → ENNReal := fun t => ∑ x : F, ∑ path : FiniteTrajectory (BitString n) t,
    if path ∈ leadingOnesFiniteFirstCrossingSet r x.val t then
      ENNReal.ofReal (finiteTrajectoryWeight P t x.val path) else 0
  have hparity (t : ℕ) : E t = S t := scoreFiber_finiteCrossing_parity rate ell r hell
  have hpartition (t : ℕ) : E t + S t = C t := by
    dsimp only [E, S, C]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro path _
    have hc := mem_leadingOnesFiniteFirstCrossingSet_iff_exact_or_skip r x.val path
    by_cases he : leadingOnesFirstCrossingExact r (x.val, path)
    · have hs : ¬ leadingOnesFirstCrossingSkip r (x.val, path) := by
        intro hs
        have heq := he.2
        have hlt := hs.2
        omega
      have hm := hc.mpr (Or.inl he)
      simp [he, hs, hm]
    · by_cases hs : leadingOnesFirstCrossingSkip r (x.val, path)
      · have hm := hc.mpr (Or.inr hs)
        simp [he, hs, hm]
      · have hm : path ∉ leadingOnesFiniteFirstCrossingSet r x.val t := by
          intro hm
          rcases hc.mp hm with he' | hs'
          · exact he he'
          · exact hs hs'
        simp [he, hs, hm]
  have hctime (t : ℕ) : C t = ∑ x : F, ENNReal.ofReal
      (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t) rate r x.val) := by
    dsimp only [C]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ path : FiniteTrajectory (BitString n) t,
      if path ∈ leadingOnesFiniteFirstCrossingSet r x.val t then
        ENNReal.ofReal (finiteTrajectoryWeight P t x.val path) else 0) =
      ENNReal.ofReal (∑ path : FiniteTrajectory (BitString n) t,
        if path ∈ leadingOnesFiniteFirstCrossingSet r x.val t then finiteTrajectoryWeight P t x.val path else 0)
    have hn : ∀ path ∈ (Finset.univ : Finset (FiniteTrajectory (BitString n) t)),
        0 ≤ (if path ∈ leadingOnesFiniteFirstCrossingSet r x.val t then
          finiteTrajectoryWeight P t x.val path else 0) := by
      intro path _
      split_ifs
      · exact finiteTrajectoryWeight_nonneg P hP t x.val path
      · exact le_rfl
    rw [ENNReal.ofReal_sum_of_nonneg hn]
    apply Finset.sum_congr rfl
    intro path _
    split_ifs <;> simp
  have hCsum : (∑' t : ℕ, C t) = (Fintype.card F : ENNReal) := by
    calc
      _ = ∑' t : ℕ, ∑ x : F, ENNReal.ofReal
          (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t) rate r x.val) := tsum_congr hctime
      _ = ∑' t : ℕ, ∑' x : F, ENNReal.ofReal
          (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t) rate r x.val) := by simp only [tsum_fintype]
      _ = ∑' x : F, ∑' t : ℕ, ENNReal.ofReal
          (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t) rate r x.val) := ENNReal.tsum_comm
      _ = ∑ x : F, ∑' t : ℕ, ENNReal.ofReal
          (leadingOnesAdaptiveFixedInitialFirstCrossingMass (t := t) rate r x.val) := by rw [tsum_fintype]
      _ = ∑ _x : F, (1 : ENNReal) := Finset.sum_congr rfl (fun x _ =>
          adaptiveFirstCrossing_fixedInitial_tsum_one rate hrate hexit r x.val)
      _ = _ := by simp
  have hdouble (t : ℕ) : (2 : ENNReal) * E t = C t := by
    calc
      (2 : ENNReal) * E t = E t + E t := two_mul _
      _ = E t + S t := congrArg (fun z => E t + z) (hparity t)
      _ = C t := hpartition t
  have hdoubleSum : (2 : ENNReal) * (∑' t : ℕ, E t) = (Fintype.card F : ENNReal) := by
    calc
      _ = ∑' t : ℕ, (2 : ENNReal) * E t := (ENNReal.tsum_mul_left).symm
      _ = ∑' t : ℕ, C t := tsum_congr hdouble
      _ = _ := hCsum
  have htime (t : ℕ) : (∑ x : F, transitionTrajectoryMeasure P hP x.val
      (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) = E t := by
    apply Finset.sum_congr rfl
    intro x _
    rw [proposed_leadingOnesAdaptive_firstVisitMass_eq_exactCrossingCylinder rate hrate x.val r t]
    change transitionTrajectoryMeasure P hP x.val
      (transitionTrajectoryTail t ⁻¹' leadingOnesFiniteFirstCrossingExactSet r x.val t) = _
    rw [scoreFiber_cylinder_eq_finiteSum rate hrate x.val t (leadingOnesFiniteFirstCrossingExactSet r x.val t)]
    apply Finset.sum_congr rfl
    intro path _
    change (if leadingOnesFirstCrossingExact r (x.val, path) then _ else _) = _
    split_ifs <;> rfl
  have helln : ell < n := lt_trans hell r.isLt
  let witness : BitString n := fun j => decide (j.val < ell)
  have hwitness : leadingOnes witness = ell := by
    apply leadingOnes_eq_of_prefix_true_bit_false witness ⟨ell, helln⟩
    · intro j hj
      simp [witness, hj]
    · simp [witness]
  letI : Nonempty F := ⟨⟨witness, hwitness⟩⟩
  have hcard0 : (Fintype.card F : ENNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  have hcardTop : (Fintype.card F : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  let V : ENNReal := (Fintype.card F : ENNReal)⁻¹ * ∑' t : ℕ, E t
  have hnorm : (2 : ENNReal) * V = 1 := by
    calc
      _ = (Fintype.card F : ENNReal)⁻¹ * ((2 : ENNReal) * ∑' t : ℕ, E t) := by dsimp [V]; ac_rfl
      _ = (Fintype.card F : ENNReal)⁻¹ * (Fintype.card F : ENNReal) := by rw [hdoubleSum]
      _ = 1 := ENNReal.inv_mul_cancel hcard0 hcardTop
  have hV : V = (1 / 2 : ENNReal) := by
    have htwo : (2 : ENNReal)⁻¹ * (2 : ENNReal) = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc
      V = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * V) := by rw [← mul_assoc, htwo, one_mul]
      _ = (2 : ENNReal)⁻¹ * 1 := by rw [hnorm]
      _ = _ := by simp [one_div]
  change (Fintype.card F : ENNReal)⁻¹ * (∑ x : F, ∑' t : ℕ,
    transitionTrajectoryMeasure P hP x.val (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) = _
  calc
    _ = (Fintype.card F : ENNReal)⁻¹ * (∑' x : F, ∑' t : ℕ,
        transitionTrajectoryMeasure P hP x.val (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) := by rw [tsum_fintype]
    _ = (Fintype.card F : ENNReal)⁻¹ * (∑' t : ℕ, ∑' x : F,
        transitionTrajectoryMeasure P hP x.val (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) := by rw [ENNReal.tsum_comm]
    _ = (Fintype.card F : ENNReal)⁻¹ * (∑' t : ℕ, ∑ x : F,
        transitionTrajectoryMeasure P hP x.val (proposed_leadingOnesAdaptive_firstVisitAtTimeSet x.val r t)) := by simp only [tsum_fintype]
    _ = V := by congr 1; exact tsum_congr htime
    _ = _ := hV

end ECRuntime
