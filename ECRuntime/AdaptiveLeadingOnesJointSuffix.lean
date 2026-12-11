import ECRuntime.AdaptiveLeadingOnesFiniteCrossingParity
import ECRuntime.AdaptiveLeadingOnesMonotoneTrajectory
import ECRuntime.GenericFiniteCylinderMarginal
import ECRuntime.LeadingOnesExactStayBranch
import ECRuntime.LeadingOnesLevelChargeExpectation

open scoped BigOperators ENNReal
open MeasureTheory
namespace ECRuntime

private theorem positiveHistory_preCrossing
    {n : ℕ} (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (r : Fin n) :
    ∀ (t : ℕ) (x : BitString n) (path : FiniteTrajectory (BitString n) t),
      0 < finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x path →
      leadingOnes x ≤ leadingOnes (finiteTrajectoryEndpoint x t path) ∧
        (leadingOnes (finiteTrajectoryEndpoint x t path) < r.val →
          leadingOnesPreCrossing r t x path) := by
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  intro t
  induction t with
  | zero =>
      intro x path _
      exact ⟨le_rfl, fun _ => trivial⟩
  | succ t ih =>
      intro x path hw
      change 0 < P x (path 0) * finiteTrajectoryWeight P t (path 0) (Fin.tail path) at hw
      have hfirst : 0 < P x (path 0) :=
        pos_of_mul_pos_left hw (finiteTrajectoryWeight_nonneg P hP t (path 0) (Fin.tail path))
      have htail : 0 < finiteTrajectoryWeight P t (path 0) (Fin.tail path) :=
        pos_of_mul_pos_right hw (hP.1 x (path 0))
      obtain ⟨hle, hpre⟩ := ih (path 0) (Fin.tail path) htail
      have hpot := proposed_leadingOnesAdaptive_hasPotentialNonincreasingTransitionSupport
        rate x (path 0) hfirst
      have hx := leadingOnes_le x
      have hy := leadingOnes_le (path 0)
      dsimp only [leadingOnesPotential] at hpot
      have hstep : leadingOnes x ≤ leadingOnes (path 0) := by omega
      rw [finiteTrajectoryEndpoint_succ]
      refine ⟨hstep.trans hle, ?_⟩
      intro hbelow
      exact ⟨lt_of_le_of_lt (hstep.trans hle) hbelow, hpre hbelow⟩

private theorem weight_zero_of_endpoint_below_not_pre
    {n t : ℕ} (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (r : Fin n) (x : BitString n) (path : FiniteTrajectory (BitString n) t)
    (hbelow : leadingOnes (finiteTrajectoryEndpoint x t path) < r.val)
    (hnot : ¬ leadingOnesPreCrossing r t x path) :
    finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x path = 0 := by
  by_contra hne
  have hn := finiteTrajectoryWeight_nonneg (leadingOnesAdaptiveTransition rate)
    (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) t x path
  have hp : 0 < finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x path :=
    lt_of_le_of_ne hn (Ne.symm hne)
  exact hnot ((positiveHistory_preCrossing rate hrate r t x path hp).2 hbelow)

private theorem endpoint_flip {n t : ℕ} (r : Fin n) (x : BitString n)
    (path : FiniteTrajectory (BitString n) t) :
    finiteTrajectoryEndpoint (leadingOnesCoordinateFlip r x) t
        (leadingOnesFiniteTrajectoryFlip r path) =
      leadingOnesCoordinateFlip r (finiteTrajectoryEndpoint x t path) := by
  cases t <;> rfl

private theorem endpointBelow_flip_weight {n t : ℕ} (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (r : Fin n) (x : BitString n) (path : FiniteTrajectory (BitString n) t)
    (hbelow : leadingOnes (finiteTrajectoryEndpoint x t path) < r.val) :
    finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t
        (leadingOnesCoordinateFlip r x) (leadingOnesFiniteTrajectoryFlip r path) =
      finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t x path := by
  by_cases hpre : leadingOnesPreCrossing r t x path
  · exact proposed_leadingOnesAdaptive_finiteTrajectory_flipWeight rate r t x path hpre
  · have hz := weight_zero_of_endpoint_below_not_pre rate hrate r x path hbelow hpre
    have hbelowFlip : leadingOnes
        (finiteTrajectoryEndpoint (leadingOnesCoordinateFlip r x) t
          (leadingOnesFiniteTrajectoryFlip r path)) < r.val := by
      rw [endpoint_flip]
      exact (leadingOnes_coordinateFlip_lt_iff (finiteTrajectoryEndpoint x t path) r).mpr hbelow
    have hnotFlip : ¬ leadingOnesPreCrossing r t (leadingOnesCoordinateFlip r x)
        (leadingOnesFiniteTrajectoryFlip r path) := by
      intro hp
      exact hpre ((leadingOnesPreCrossing_flip_iff r t x path).mp hp)
    have hzFlip := weight_zero_of_endpoint_below_not_pre rate hrate r
      (leadingOnesCoordinateFlip r x) (leadingOnesFiniteTrajectoryFlip r path) hbelowFlip hnotFlip
    rw [hz, hzFlip]

private noncomputable def uniformEndpointMass {n : ℕ} [MeasurableSpace (BitString n)]
    [MeasurableSingletonClass (BitString n)] (rate : ℕ → ℝ)
    (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (t : ℕ) (y : BitString n) : ENNReal :=
  (Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ x : BitString n,
    transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
      (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) x
      {path : ℕ → BitString n | transitionTrajectoryState x path t = y}

private theorem uniformEndpointMass_eq_finiteSum {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (t : ℕ) (y : BitString n) :
    uniformEndpointMass rate hrate t y = (Fintype.card (BitString n) : ENNReal)⁻¹ *
      ∑ h : LeadingOnesFiniteHistory n t, if finiteTrajectoryEndpoint h.1 t h.2 = y then
        ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t h.1 h.2)
      else 0 := by
  classical
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  have hsingle (x : BitString n) :
      transitionTrajectoryMeasure P hP x
        {path : ℕ → BitString n | transitionTrajectoryState x path t = y} =
      ∑ path : FiniteTrajectory (BitString n) t, if finiteTrajectoryEndpoint x t path = y then
        ENNReal.ofReal (finiteTrajectoryWeight P t x path) else 0 := by
    let S : Set (FiniteTrajectory (BitString n) t) := {path | finiteTrajectoryEndpoint x t path = y}
    have he : {path : ℕ → BitString n | transitionTrajectoryState x path t = y} =
        transitionTrajectoryTail t ⁻¹' S := by
      ext path
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage,
        finiteTrajectoryEndpoint_transitionTrajectoryTail]
    rw [he, proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure
      P hP x t S S.to_countable.measurableSet,
      finiteTrajectoryMeasure_apply_eq_ofReal_setWeight P hP t x S]
    unfold finiteTrajectorySetWeight
    simp only [S, Set.mem_setOf_eq]
    have hn : ∀ path ∈ (Finset.univ : Finset (FiniteTrajectory (BitString n) t)),
        0 ≤ (if finiteTrajectoryEndpoint x t path = y then finiteTrajectoryWeight P t x path else 0) := by
      intro path _
      by_cases hp : finiteTrajectoryEndpoint x t path = y
      · simpa [hp] using finiteTrajectoryWeight_nonneg P hP t x path
      · simp [hp]
    calc
      _ = ENNReal.ofReal (∑ path : FiniteTrajectory (BitString n) t,
          if finiteTrajectoryEndpoint x t path = y then finiteTrajectoryWeight P t x path else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro path _
        by_cases hp : finiteTrajectoryEndpoint x t path = y <;> simp [hp]
      _ = ∑ path : FiniteTrajectory (BitString n) t,
          ENNReal.ofReal (if finiteTrajectoryEndpoint x t path = y then finiteTrajectoryWeight P t x path else 0) :=
        ENNReal.ofReal_sum_of_nonneg hn
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro path _
    by_cases hp : finiteTrajectoryEndpoint x t path = y <;> simp [hp]
  unfold uniformEndpointMass
  congr 1
  calc
    _ = ∑ x : BitString n, ∑ path : FiniteTrajectory (BitString n) t,
        if finiteTrajectoryEndpoint x t path = y then
          ENNReal.ofReal (finiteTrajectoryWeight P t x path) else 0 :=
      Finset.sum_congr rfl (fun x _ => hsingle x)
    _ = _ := (Fintype.sum_prod_type (fun h : BitString n × FiniteTrajectory (BitString n) t =>
      if finiteTrajectoryEndpoint h.1 t h.2 = y then
        ENNReal.ofReal (finiteTrajectoryWeight P t h.1 h.2) else 0)).symm

private theorem uniformEndpointMass_flip {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (t : ℕ) (y : BitString n) (r : Fin n) (hy : leadingOnes y < r.val) :
    uniformEndpointMass rate hrate t (leadingOnesCoordinateFlip r y) =
      uniformEndpointMass rate hrate t y := by
  classical
  symm
  rw [uniformEndpointMass_eq_finiteSum rate hrate t y,
    uniformEndpointMass_eq_finiteSum rate hrate t (leadingOnesCoordinateFlip r y)]
  congr 1
  refine Fintype.sum_equiv (leadingOnesFiniteHistoryFlipEquiv (t := t) r) _ _ ?_
  intro h
  change (if finiteTrajectoryEndpoint h.1 t h.2 = y then
    ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t h.1 h.2) else 0) =
    (if finiteTrajectoryEndpoint (leadingOnesCoordinateFlip r h.1) t
      (leadingOnesFiniteTrajectoryFlip r h.2) = leadingOnesCoordinateFlip r y then
      ENNReal.ofReal (finiteTrajectoryWeight (leadingOnesAdaptiveTransition rate) t
        (leadingOnesCoordinateFlip r h.1) (leadingOnesFiniteTrajectoryFlip r h.2)) else 0)
  have hend := endpoint_flip r h.1 h.2
  by_cases he : finiteTrajectoryEndpoint h.1 t h.2 = y
  · have heFlip : finiteTrajectoryEndpoint (leadingOnesCoordinateFlip r h.1) t
        (leadingOnesFiniteTrajectoryFlip r h.2) = leadingOnesCoordinateFlip r y :=
      hend.trans (congrArg (leadingOnesCoordinateFlip r) he)
    rw [if_pos he, if_pos heFlip]
    apply congrArg ENNReal.ofReal
    exact (endpointBelow_flip_weight rate hrate r h.1 h.2 (by simpa only [he] using hy)).symm
  · have heFlip : finiteTrajectoryEndpoint (leadingOnesCoordinateFlip r h.1) t
        (leadingOnesFiniteTrajectoryFlip r h.2) ≠ leadingOnesCoordinateFlip r y := by
      intro hf
      exact he (leadingOnesCoordinateFlip_injective r (hend.symm.trans hf))
    rw [if_neg he, if_neg heFlip]

private theorem eq_of_suffix_flip_invariant {n : ℕ} (M : BitString n → ENNReal)
    (ell : ℕ) (hell : ell < n)
    (hflip : ∀ z : BitString n, leadingOnes z = ell → ∀ r : Fin n, ell < r.val →
      M (leadingOnesCoordinateFlip r z) = M z)
    (x y : BitString n) (hx : leadingOnes x = ell) (hy : leadingOnes y = ell) : M x = M y := by
  classical
  let l : Fin n := ⟨ell, hell⟩
  have hprefix (r : Fin n) (hr : r.val ≤ ell) : x r = y r := by
    rcases lt_or_eq_of_le hr with hlt | heq
    · rw [bit_eq_true_of_lt_leadingOnes x r (by omega), bit_eq_true_of_lt_leadingOnes y r (by omega)]
    · have hrl : r = l := Fin.ext heq
      subst r
      rw [bit_eq_false_of_leadingOnes_eq x l hx, bit_eq_false_of_leadingOnes_eq y l hy]
  let D : MutationMask n := Finset.univ.filter (fun r => x r ≠ y r)
  have hD : ∀ r ∈ D, ell < r.val := by
    intro r hr
    have hne : x r ≠ y r := (Finset.mem_filter.mp hr).2
    by_contra hnot
    exact hne (hprefix r (le_of_not_gt hnot))
  have hmask : ∀ mask : MutationMask n, (∀ r ∈ mask, ell < r.val) →
      leadingOnes (mutateWithMask x mask) = ell ∧ M (mutateWithMask x mask) = M x := by
    intro mask
    induction mask using Finset.induction_on with
    | empty => intro _; simp [hx]
    | @insert r mask hrnot ih =>
        intro hs
        have hr : ell < r.val := hs r (Finset.mem_insert_self _ _)
        obtain ⟨hlo, hm⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        have hins : mutateWithMask x (insert r mask) =
            leadingOnesCoordinateFlip r (mutateWithMask x mask) := by
          funext j
          by_cases hjr : j = r
          · subst j; simp [mutateWithMask, leadingOnesCoordinateFlip, hrnot]
          · simp [mutateWithMask, leadingOnesCoordinateFlip, hjr]
        rw [hins]
        refine ⟨?_, (hflip (mutateWithMask x mask) hlo r hr).trans hm⟩
        exact (leadingOnes_coordinateFlip_eq_of_lt (mutateWithMask x mask) r (by omega)).trans hlo
  have hmut : mutateWithMask x D = y := by
    funext r
    by_cases hxy : x r = y r
    · simp [mutateWithMask, D, hxy]
    · have hrD : r ∈ D := by simp [D, hxy]
      simp only [mutateWithMask, if_pos hrD]
      cases hxr : x r <;> cases hyr : y r <;> simp_all [flipBit]
  have hm := (hmask D hD).2
  rw [hmut] at hm
  exact hm.symm

/-- Full joint suffix uniformity at deterministic times, stated without division
by a possibly zero score-event probability. Only inclusive rate bounds are needed. -/
theorem leadingOnesAdaptive_uniformEndpoint_scoreFiber_joint
    {n : ℕ} [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (rate : ℕ → ℝ) (hrate : ∀ j : ℕ, j ≤ n → 0 ≤ rate j ∧ rate j ≤ 1)
    (t : ℕ) (ell : ℕ) (hell : ell < n) (x : BitString n) (hx : leadingOnes x = ell) :
    (Fintype.card {y : BitString n // leadingOnes y = ell} : ENNReal) *
      ((Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ z : BitString n,
        transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
          (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) z
          {path : ℕ → BitString n | transitionTrajectoryState z path t = x}) =
    (Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ z : BitString n,
      transitionTrajectoryMeasure (leadingOnesAdaptiveTransition rate)
        (proposed_leadingOnesAdaptive_transition_stochastic rate hrate) z
        {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState z path t) = ell} := by
  classical
  let F := {y : BitString n // leadingOnes y = ell}
  let P := leadingOnesAdaptiveTransition (n := n) rate
  let hP := proposed_leadingOnesAdaptive_transition_stochastic rate hrate
  let M : BitString n → ENNReal := uniformEndpointMass rate hrate t
  have hconst (y : F) : M y.val = M x := by
    apply eq_of_suffix_flip_invariant M ell hell
      (fun z hz r hr => uniformEndpointMass_flip rate hrate t z r (by omega)) y.val x y.property hx
  have hpartition (z : BitString n) :
      (∑ y : F, transitionTrajectoryMeasure P hP z
        {path : ℕ → BitString n | transitionTrajectoryState z path t = y.val}) =
      transitionTrajectoryMeasure P hP z
        {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState z path t) = ell} := by
    have hp := tsum_measure_preimage_singleton (μ := transitionTrajectoryMeasure P hP z)
      (f := fun path : ℕ → BitString n => transitionTrajectoryState z path t)
      (Set.to_countable ({y : BitString n | leadingOnes y = ell}))
      (fun y _ => (measurableSet_singleton y).preimage (measurable_transitionTrajectoryState_fixed z t))
    change (∑' y : F, transitionTrajectoryMeasure P hP z
      {path : ℕ → BitString n | transitionTrajectoryState z path t = y.val}) =
      transitionTrajectoryMeasure P hP z
        {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState z path t) = ell} at hp
    simpa only [tsum_fintype] using hp
  change (Fintype.card F : ENNReal) * M x = (Fintype.card (BitString n) : ENNReal)⁻¹ *
    ∑ z : BitString n, transitionTrajectoryMeasure P hP z
      {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState z path t) = ell}
  calc
    (Fintype.card F : ENNReal) * M x = ∑ y : F, M y.val := by
      rw [show (∑ y : F, M y.val) = ∑ _y : F, M x from Finset.sum_congr rfl (fun y _ => hconst y)]
      simp
    _ = (Fintype.card (BitString n) : ENNReal)⁻¹ * ∑ z : BitString n, ∑ y : F,
        transitionTrajectoryMeasure P hP z
          {path : ℕ → BitString n | transitionTrajectoryState z path t = y.val} := by
      dsimp only [M, uniformEndpointMass]
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by congr 1; exact Finset.sum_congr rfl (fun z _ => hpartition z)

end ECRuntime
