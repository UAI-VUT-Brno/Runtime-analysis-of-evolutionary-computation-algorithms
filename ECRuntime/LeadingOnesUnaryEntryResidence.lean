import ECRuntime.FirstZeroHazard
import ECRuntime.LeadingOnesFirstCrossingMass
import ECRuntime.LeadingOnesFirstCrossingMeasure
import ECRuntime.LeadingOnesExactStayBranch
import ECRuntime.GenericFiniteCylinderMarginal

open scoped BigOperators ENNReal Classical
open MeasureTheory
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07: uniform crossing parity and geometric residence for the actual
static unary mask law. Finite parity alone does not normalize eventual entry. -/

/-- The LeadingOnes exit mask is exactly the minimum-flipped-coordinate event. -/
private theorem leadingOnes_exitMask_iff_lowest {n : ℕ} (i : Fin n) (mask : MutationMask n) :
    leadingOnesExitMaskEvent i mask ↔ mask ∈ lowestMaskEvent i := by
  rw [leadingOnesExitMaskEvent, mem_lowestMaskEvent_iff]
  constructor
  · rintro ⟨hi, hp⟩
    refine ⟨hi, ?_⟩
    intro j hj
    by_contra hnot
    exact hp j (by omega) hj
  · rintro ⟨hi, hp⟩
    refine ⟨hi, ?_⟩
    intro j hj hjmem
    have := hp j hjmem
    omega

/-- Existing maskwise LeadingOnes symmetry lifts to the complete mutation row. -/
private theorem leadingOnes_transition_coordinateFlip {n : ℕ}
    (law : StaticUnaryUnbiasedMutation n) (parent next : BitString n) (i : Fin n)
    (hparent : leadingOnes parent < i.val) :
    law.transition leadingOnesReal (leadingOnesCoordinateFlip i parent)
        (leadingOnesCoordinateFlip i next) = law.transition leadingOnesReal parent next := by
  classical
  unfold transition finiteRandomTransition pushforwardWeight
  apply Finset.sum_congr rfl
  intro mask _
  rw [selectedAfterMask_leadingOnes_coordinateFlip parent i mask hparent]
  by_cases hnext : selectedAfterMask leadingOnesReal parent mask = next
  · simp [hnext]
  · have hflipNe : leadingOnesCoordinateFlip i (selectedAfterMask leadingOnesReal parent mask) ≠
        leadingOnesCoordinateFlip i next := by
      intro h
      exact hnext (leadingOnesCoordinateFlip_injective i h)
    simp [hnext, hflipNe]

/-- Full pre-crossing histories preserve weight under the pivot-bit involution. -/
private theorem leadingOnes_preCrossing_weight_flip {n : ℕ}
    (law : StaticUnaryUnbiasedMutation n) (i : Fin n) :
    ∀ (t : ℕ) (x : BitString n) (path : FiniteTrajectory (BitString n) t),
      leadingOnesPreCrossing i t x path →
      finiteTrajectoryWeight (law.transition leadingOnesReal) t
          (leadingOnesCoordinateFlip i x) (leadingOnesFiniteTrajectoryFlip i path) =
        finiteTrajectoryWeight (law.transition leadingOnesReal) t x path := by
  intro t
  induction t with
  | zero => intro x path _; rfl
  | succ t ih =>
    intro x path hpre
    rcases hpre with ⟨hx, htail⟩
    change law.transition leadingOnesReal (leadingOnesCoordinateFlip i x)
          (leadingOnesCoordinateFlip i (path 0)) *
        finiteTrajectoryWeight (law.transition leadingOnesReal) t
          (leadingOnesCoordinateFlip i (path 0))
          (Fin.tail (leadingOnesFiniteTrajectoryFlip i path)) =
      law.transition leadingOnesReal x (path 0) *
        finiteTrajectoryWeight (law.transition leadingOnesReal) t (path 0) (Fin.tail path)
    rw [leadingOnes_transition_coordinateFlip law x (path 0) i hx,
      leadingOnesFiniteTrajectoryFlip_tail, ih (path 0) (Fin.tail path) htail]

/-- Under uniform initialization, exact and skipped entry have the same mass
at each crossing time for the actual unary mutation kernel. -/
theorem leadingOnes_uniformFirstCrossing_exact_eq_skip {n t : ℕ}
    (law : StaticUnaryUnbiasedMutation n) (i : Fin n) :
    ((Fintype.card (BitString n) : ℝ)⁻¹) *
        (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
          finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0) =
      ((Fintype.card (BitString n) : ℝ)⁻¹) *
        (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingSkip i h then
          finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0) := by
  classical
  apply congrArg (fun z : ℝ => ((Fintype.card (BitString n) : ℝ)⁻¹) * z)
  refine Fintype.sum_equiv (leadingOnesFiniteHistoryFlipEquiv (t := t) i)
    (fun h : LeadingOnesFiniteHistory n t => if leadingOnesFirstCrossingExact i h then
      finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0)
    (fun h : LeadingOnesFiniteHistory n t => if leadingOnesFirstCrossingSkip i h then
      finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0) ?_
  intro h
  change (if leadingOnesFirstCrossingExact i h then
      finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0) =
    (if leadingOnesFirstCrossingSkip i (leadingOnesFiniteHistoryFlip i h) then
      finiteTrajectoryWeight (law.transition leadingOnesReal) t
        (leadingOnesFiniteHistoryFlip i h).1 (leadingOnesFiniteHistoryFlip i h).2 else 0)
  by_cases hexact : leadingOnesFirstCrossingExact i h
  · have hs := (leadingOnesFirstCrossingSkip_flip_iff_exact i h).2 hexact
    rw [if_pos hexact, if_pos hs]
    exact (leadingOnes_preCrossing_weight_flip law i t h.1 h.2 hexact.1).symm
  · have hs : ¬leadingOnesFirstCrossingSkip i (leadingOnesFiniteHistoryFlip i h) := by
      intro hs
      exact hexact ((leadingOnesFirstCrossingSkip_flip_iff_exact i h).1 hs)
    rw [if_neg hexact, if_neg hs]

/-- The actual exit mass retains every radius of the original mask law. -/
theorem leadingOnes_exactLevel_exitMass_eq {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (x : BitString n) (i : Fin n) (hlevel : leadingOnes x = i.val) :
    finiteEventMass (law.transition leadingOnesReal x) (fun y => leadingOnes y ≠ i.val) =
      law.maskEventMass (lowestMaskEvent i) := by
  classical
  change finiteEventMass (pushforwardWeight law.weight (selectedAfterMask leadingOnesReal x))
      (fun y => leadingOnes y ≠ i.val) = law.maskEventMass (lowestMaskEvent i)
  rw [finiteEventMass_pushforwardWeight]
  change finiteEventMass law.weight
      (fun mask => leadingOnes (selectedAfterMask leadingOnesReal x mask) ≠ i.val) =
    ∑ mask ∈ lowestMaskEvent i, law.weight mask
  apply finiteEventMass_eq_sum_finset_of_iff
  intro mask
  exact (leadingOnes_selectedAfterMask_ne_level_iff_exitMaskEvent x i hlevel mask).trans
    (leadingOnes_exitMask_iff_lowest i mask)

/-- Actual finite residence at a LeadingOnes level is geometric under the
original static mutation law, without an assumed residence formula. -/
theorem leadingOnes_finiteLevelSurvival_eq_pow {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (i : Fin n) (k : ℕ) (x : BitString n) (hlevel : leadingOnes x = i.val) :
    finiteLevelSurvival (law.transition leadingOnesReal)
      ({y : BitString n | leadingOnes y = i.val} : Set (BitString n)) k x =
        (1 - law.maskEventMass (lowestMaskEvent i)) ^ k := by
  classical
  exact finiteLevelSurvival_eq_geometric_of_exact_exit_mass (law.transition leadingOnesReal)
    ({y : BitString n | leadingOnes y = i.val} : Set (BitString n))
    (law.transition_stochastic leadingOnesReal) (law.maskEventMass (lowestMaskEvent i))
    (fun z hz => leadingOnes_exactLevel_exitMass_eq law z i hz) k x hlevel

/-- A singleton at the first zero supplies actual positive boundary progress. -/
private theorem leadingOnes_boundary_progress_mass_lower {n : ℕ}
    (law : StaticUnaryUnbiasedMutation n) (i : Fin n) (x : BitString n)
    (hx : 0 < leadingOnesBoundaryPotential i x) :
    law.oneBitMass / (n : ℝ) ≤ finiteEventMass law.weight
      (fun mask => leadingOnesBoundaryPotential i (selectedAfterMask leadingOnesReal x mask) <
        leadingOnesBoundaryPotential i x) := by
  classical
  have hbelow : leadingOnes x < i.val := by simpa [leadingOnesBoundaryPotential] using hx
  have hn : 0 < n := by omega
  let j : Fin n := ⟨leadingOnes x, lt_trans hbelow i.isLt⟩
  have hevent : leadingOnesExitMaskEvent j ({j} : MutationMask n) := by
    constructor
    · simp
    · intro a ha ham
      have haj : a = j := Finset.mem_singleton.mp ham
      subst a
      omega
  have hgt := (leadingOnes_selectedAfterMask_gt_iff_exitMaskEvent x j rfl
    ({j} : MutationMask n)).2 hevent
  have hbetter : leadingOnesBoundaryPotential i
      (selectedAfterMask leadingOnesReal x ({j} : MutationMask n)) <
        leadingOnesBoundaryPotential i x := by
    change leadingOnes x < leadingOnes (selectedAfterMask leadingOnesReal x ({j} : MutationMask n)) at hgt
    unfold leadingOnesBoundaryPotential
    omega
  calc
    law.oneBitMass / (n : ℝ) = law.weight ({j} : MutationMask n) :=
      (law.singletonWeight_eq_oneBitMass_div hn j).symm
    _ = ∑ mask ∈ ({({j} : MutationMask n)} : Finset (MutationMask n)), law.weight mask := by simp
    _ ≤ _ := by
      apply sum_le_finiteEventMass_of_subset
      · exact law.weight_nonneg
      · intro mask hm
        have hmask : mask = ({j} : MutationMask n) := Finset.mem_singleton.mp hm
        simpa [hmask] using hbetter

/-- Positive actual singleton mass makes every LeadingOnes boundary runtime finite. -/
theorem leadingOnes_boundary_runtimeSup_ne_top {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (hp : 0 < law.oneBitMass) (i : Fin n) (x : BitString n) :
    runtimeSup (law.transition leadingOnesReal)
      (potentialTarget (leadingOnesBoundaryPotential i)) x ≠ ⊤ := by
  classical
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hiR : 0 < ((i.val + 1 : ℕ) : ℝ) := by positivity
  let rate : ℝ := (law.oneBitMass / (n : ℝ)) / ((i.val + 1 : ℕ) : ℝ)
  have hrate : 0 < rate := div_pos (div_pos hp hnR) hiR
  have hprogress : ∀ z : BitString n, 0 < leadingOnesBoundaryPotential i z →
      (leadingOnesBoundaryPotential i z : ℝ) * rate ≤ finiteEventMass law.weight
        (fun mask => leadingOnesBoundaryPotential i (selectedAfterMask leadingOnesReal z mask) <
          leadingOnesBoundaryPotential i z) := by
    intro z hz
    have hVnat : leadingOnesBoundaryPotential i z ≤ i.val + 1 := by
      unfold leadingOnesBoundaryPotential
      omega
    have hV : (leadingOnesBoundaryPotential i z : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast hVnat
    have hfrac : (leadingOnesBoundaryPotential i z : ℝ) / ((i.val + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hiR).2 hV
    calc
      (leadingOnesBoundaryPotential i z : ℝ) * rate =
          (law.oneBitMass / (n : ℝ)) *
            ((leadingOnesBoundaryPotential i z : ℝ) / ((i.val + 1 : ℕ) : ℝ)) := by
        dsimp [rate]
        ring
      _ ≤ (law.oneBitMass / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (div_nonneg hp.le hnR.le)
      _ = law.oneBitMass / (n : ℝ) := by ring
      _ ≤ _ := leadingOnes_boundary_progress_mass_lower law i z hz
  have hB := harmonicFitnessLevel_finiteHorizonBound
    (w := fun (_z : BitString n) (mask : MutationMask n) => law.weight mask)
    (step := selectedAfterMask leadingOnesReal) (V := leadingOnesBoundaryPotential i)
    (rate := rate) (hrate := hrate) (hw := fun _ mask => law.weight_nonneg mask)
    (hsum := fun _ => law.weight_sum)
    (hmono := fun z mask => leadingOnesBoundaryPotential_selectedAfterMask_le i z mask)
    (hprogress := hprogress)
  have hB' : HasUniformFiniteHorizonRuntimeBound (law.transition leadingOnesReal)
      (potentialTarget (leadingOnesBoundaryPotential i))
      (harmonicLevelRuntime rate (leadingOnesBoundaryPotential i)) := by
    simpa only [transition] using hB
  exact ne_top_of_le_ne_top (by simp) (runtimeSup_le_of_uniform_bound
    (law.transition leadingOnesReal) (potentialTarget (leadingOnesBoundaryPotential i))
    (harmonicLevelRuntime rate (leadingOnesBoundaryPotential i)) hB' x)

/-- Finite boundary runtime normalizes the disjoint actual first-crossing cylinders. -/
private theorem leadingOnes_firstCrossing_tsum_eq_one_of_runtimeSup_ne_top
    {n : ℕ} [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (P : TransitionMatrix (BitString n)) (hP : IsStochastic P) (i : Fin n) (x : BitString n)
    (hrun : runtimeSup P (potentialTarget (leadingOnesBoundaryPotential i)) x ≠ ⊤) :
    (∑' t : ℕ, ENNReal.ofReal (finiteTrajectorySetWeight P t x
      (leadingOnesFiniteFirstCrossingSet i x t))) = 1 := by
  classical
  have hlintegral : (∫⁻ path : ℕ → BitString n,
      transitionTrajectoryFirstHittingTime (potentialTarget (leadingOnesBoundaryPotential i)) x path
      ∂transitionTrajectoryMeasure P hP x) ≠ ⊤ := by
    rw [transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup
      P (potentialTarget (leadingOnesBoundaryPotential i)) hP x]
    exact hrun
  have hae : ∀ᵐ path ∂transitionTrajectoryMeasure P hP x,
      transitionTrajectoryFirstHittingTime (potentialTarget (leadingOnesBoundaryPotential i)) x path < ⊤ :=
    ae_lt_top (measurable_transitionTrajectoryFirstHittingTime
      (potentialTarget (leadingOnesBoundaryPotential i)) x) hlintegral
  rw [ae_iff] at hae
  have hcomp : transitionTrajectoryMeasure P hP x
      (leadingOnesEventuallyCrossesBoundarySet i x)ᶜ = 0 := by
    have hset : (leadingOnesEventuallyCrossesBoundarySet i x)ᶜ =
        {path | transitionTrajectoryFirstHittingTime
          (potentialTarget (leadingOnesBoundaryPotential i)) x path = ⊤} := by
      ext path
      simp [leadingOnesEventuallyCrossesBoundarySet, lt_top_iff_ne_top]
    rw [hset]
    simpa only [not_lt, top_le_iff] using hae
  have htotal : transitionTrajectoryMeasure P hP x
      (leadingOnesEventuallyCrossesBoundarySet i x) = 1 := by
    have hsum := measure_add_measure_compl (μ := transitionTrajectoryMeasure P hP x)
      (measurableSet_leadingOnesEventuallyCrossesBoundarySet i x)
    rw [hcomp] at hsum
    simpa using hsum
  calc
    (∑' t : ℕ, ENNReal.ofReal (finiteTrajectorySetWeight P t x
        (leadingOnesFiniteFirstCrossingSet i x t))) =
        transitionTrajectoryMeasure P hP x (leadingOnesEventuallyCrossesBoundarySet i x) := by
      symm
      rw [leadingOnesEventuallyCrossesBoundarySet_eq_iUnion_firstCrossingSet i x,
        measure_iUnion (pairwise_disjoint_leadingOnesTrajectoryFirstCrossingSet i x)
          (fun t => measurableSet_leadingOnesTrajectoryFirstCrossingSet i x t)]
      apply tsum_congr
      intro t
      change transitionTrajectoryMeasure P hP x
        (transitionTrajectoryTail t ⁻¹' leadingOnesFiniteFirstCrossingSet i x t) = _
      rw [proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure
        P hP x t (leadingOnesFiniteFirstCrossingSet i x t)
        (measurableSet_leadingOnesFiniteFirstCrossingSet i x)]
      exact finiteTrajectoryMeasure_apply_eq_ofReal_setWeight P hP t x
        (leadingOnesFiniteFirstCrossingSet i x t)
    _ = 1 := htotal

/-- Under uniform initialization and positive actual singleton mass, eventual
exact entry into every nonterminal LeadingOnes level has mass one half. -/
theorem leadingOnes_uniformEventualExactEntry_eq_half {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (law : StaticUnaryUnbiasedMutation n) (hp : 0 < law.oneBitMass) (i : Fin n) :
    (∑' t : ℕ, ENNReal.ofReal (((Fintype.card (BitString n) : ℝ)⁻¹) *
      (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
        finiteTrajectoryWeight (law.transition leadingOnesReal) t h.1 h.2 else 0))) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  classical
  haveI : Nonempty (BitString n) := ⟨fun _ => false⟩
  let P : TransitionMatrix (BitString n) := law.transition leadingOnesReal
  have hP : IsStochastic P := law.transition_stochastic leadingOnesReal
  let exactMass : ℕ → ℝ := fun t => ((Fintype.card (BitString n) : ℝ)⁻¹) *
    ∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
      finiteTrajectoryWeight P t h.1 h.2 else 0
  let skipMass : ℕ → ℝ := fun t => ((Fintype.card (BitString n) : ℝ)⁻¹) *
    ∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingSkip i h then
      finiteTrajectoryWeight P t h.1 h.2 else 0
  let totalMass : ℕ → ℝ := fun t => ((Fintype.card (BitString n) : ℝ)⁻¹) *
    ∑ x : BitString n, finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingSet i x t)
  have hparity (t : ℕ) : exactMass t = skipMass t := by
    simpa only [exactMass, skipMass, P] using
      (leadingOnes_uniformFirstCrossing_exact_eq_skip (t := t) law i)
  have hsplit (t : ℕ) : totalMass t = exactMass t + skipMass t := by
    have hprod : (∑ h : LeadingOnesFiniteHistory n t,
        if h.2 ∈ leadingOnesFiniteFirstCrossingSet i h.1 t then
          finiteTrajectoryWeight P t h.1 h.2 else 0) =
        ∑ x : BitString n, finiteTrajectorySetWeight P t x
          (leadingOnesFiniteFirstCrossingSet i x t) := by
      simpa only [finiteTrajectorySetWeight] using (Fintype.sum_prod_type
        (fun h : BitString n × FiniteTrajectory (BitString n) t =>
          if h.2 ∈ leadingOnesFiniteFirstCrossingSet i h.1 t then
            finiteTrajectoryWeight P t h.1 h.2 else 0))
    calc
      totalMass t = ((Fintype.card (BitString n) : ℝ)⁻¹) *
          ∑ h : LeadingOnesFiniteHistory n t,
            if h.2 ∈ leadingOnesFiniteFirstCrossingSet i h.1 t then
              finiteTrajectoryWeight P t h.1 h.2 else 0 := by
        dsimp [totalMass]
        rw [hprod]
      _ = ((Fintype.card (BitString n) : ℝ)⁻¹) *
          ∑ h : LeadingOnesFiniteHistory n t,
            ((if leadingOnesFirstCrossingExact i h then finiteTrajectoryWeight P t h.1 h.2 else 0) +
             (if leadingOnesFirstCrossingSkip i h then finiteTrajectoryWeight P t h.1 h.2 else 0)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        by_cases he : leadingOnesFirstCrossingExact i h
        · have hc := (mem_leadingOnesFiniteFirstCrossingSet_iff_exact_or_skip i h.1 h.2).2 (Or.inl he)
          have hs : ¬leadingOnesFirstCrossingSkip i h := by
            intro hs
            have heq := he.2
            have hlt := hs.2
            omega
          simp [he, hs, hc]
        · by_cases hs : leadingOnesFirstCrossingSkip i h
          · have hc := (mem_leadingOnesFiniteFirstCrossingSet_iff_exact_or_skip i h.1 h.2).2 (Or.inr hs)
            simp [he, hs, hc]
          · have hc : h.2 ∉ leadingOnesFiniteFirstCrossingSet i h.1 t := by
              intro hc
              rcases (mem_leadingOnesFiniteFirstCrossingSet_iff_exact_or_skip i h.1 h.2).1 hc with he' | hs'
              · exact he he'
              · exact hs hs'
            simp [he, hs, hc]
      _ = exactMass t + skipMass t := by
        rw [Finset.sum_add_distrib, mul_add]
  have hhalf (t : ℕ) : exactMass t = (1 / 2 : ℝ) * totalMass t := by
    have hp' := hparity t
    have hs := hsplit t
    linarith
  have hcardReal : 0 < (Fintype.card (BitString n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BitString n))
  have hofTotal (t : ℕ) : ENNReal.ofReal (totalMass t) =
      ((Fintype.card (BitString n) : ENNReal)⁻¹) * ∑ x : BitString n,
        ENNReal.ofReal (finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingSet i x t)) := by
    dsimp [totalMass]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcardReal.le), ENNReal.ofReal_inv_of_pos hcardReal,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => finiteTrajectorySetWeight_nonneg P hP t x
        (leadingOnesFiniteFirstCrossingSet i x t))]
    simp
  have hfixed (x : BitString n) : (∑' t : ℕ, ENNReal.ofReal
      (finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingSet i x t))) = 1 := by
    apply leadingOnes_firstCrossing_tsum_eq_one_of_runtimeSup_ne_top P hP i x
    exact leadingOnes_boundary_runtimeSup_ne_top law hp i x
  have hnormalized : (∑' t : ℕ, ENNReal.ofReal (totalMass t)) = 1 := by
    calc
      (∑' t : ℕ, ENNReal.ofReal (totalMass t)) = ∑' t : ℕ,
          ((Fintype.card (BitString n) : ENNReal)⁻¹) * ∑ x : BitString n,
            ENNReal.ofReal (finiteTrajectorySetWeight P t x
              (leadingOnesFiniteFirstCrossingSet i x t)) := tsum_congr hofTotal
      _ = ((Fintype.card (BitString n) : ENNReal)⁻¹) * (∑' t : ℕ, ∑ x : BitString n,
          ENNReal.ofReal (finiteTrajectorySetWeight P t x
            (leadingOnesFiniteFirstCrossingSet i x t))) := ENNReal.tsum_mul_left
      _ = ((Fintype.card (BitString n) : ENNReal)⁻¹) * (∑ x : BitString n, ∑' t : ℕ,
          ENNReal.ofReal (finiteTrajectorySetWeight P t x
            (leadingOnesFiniteFirstCrossingSet i x t))) := by
        congr 1
        simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun (t : ℕ) (x : BitString n) =>
          ENNReal.ofReal (finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingSet i x t))))
      _ = ((Fintype.card (BitString n) : ENNReal)⁻¹) * ∑ x : BitString n, (1 : ENNReal) := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        exact hfixed x
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul, mul_one]
        apply ENNReal.inv_mul_cancel
        · exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BitString n) ≠ 0)
        · exact ENNReal.natCast_ne_top _
  change (∑' t : ℕ, ENNReal.ofReal (exactMass t)) = _
  calc
    (∑' t : ℕ, ENNReal.ofReal (exactMass t)) = ∑' t : ℕ,
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (totalMass t) := by
      apply tsum_congr
      intro t
      rw [hhalf t, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = ENNReal.ofReal (1 / 2 : ℝ) * (∑' t : ℕ, ENNReal.ofReal (totalMass t)) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [hnormalized, mul_one]

end StaticUnaryUnbiasedMutation
end ECRuntime
