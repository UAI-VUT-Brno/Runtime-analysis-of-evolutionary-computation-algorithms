import ECRuntime.LeadingOnesUnaryEntryResidence
import ECRuntime.ExactOccupationConvolutionFactorization
import ECRuntime.AEAbsorbingExpectedOccupation
import ECRuntime.ENNRealTimeLevelTsumInterchange

open scoped BigOperators ENNReal
open MeasureTheory
namespace ECRuntime
namespace StaticUnaryUnbiasedMutation

/-! P07: actual endpoint occupation and first-entry/residence convolution
for the original static unary kernel, including exit probability one. -/

/-- Actual elitist mutation never increases the LeadingOnes deficit on support. -/
private theorem leadingOnes_unary_monotone_support {n : ℕ} (law : StaticUnaryUnbiasedMutation n) :
    HasPotentialNonincreasingTransitionSupport (law.transition leadingOnesReal) leadingOnesPotential := by
  classical
  intro x y hxy
  by_contra hnle
  have hmask (mask : MutationMask n) : selectedAfterMask leadingOnesReal x mask ≠ y := by
    intro h
    apply hnle
    rw [← h]
    exact leadingOnesPotential_selectedAfterMask_le x mask
  have hzero : law.transition leadingOnesReal x y = 0 := by
    unfold transition finiteRandomTransition pushforwardWeight
    apply Finset.sum_eq_zero
    intro mask _
    simp [hmask mask]
  rw [hzero] at hxy
  exact (lt_irrefl (0 : ℝ)) hxy

/-- An exit event is bounded by the original normalized mask probability. -/
private theorem leadingOnes_unary_hazard_le_one {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (i : Fin n) : law.maskEventMass (lowestMaskEvent i) ≤ 1 := by
  calc
    law.maskEventMass (lowestMaskEvent i) ≤ ∑ mask : MutationMask n, law.weight mask := by
      unfold maskEventMass
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (lowestMaskEvent i))
      intro mask _ _
      exact law.weight_nonneg mask
    _ = 1 := law.weight_sum

/-- The genuine same-level snoc marginal factors by the actual constant stay mass. -/
private theorem leadingOnes_unary_finiteSameLevel_factor {n : ℕ} (law : StaticUnaryUnbiasedMutation n)
    (x : BitString n) (i : Fin n) (t : ℕ) :
    finiteTrajectorySetWeight (law.transition leadingOnesReal) (t + 1) x
        (leadingOnesFiniteEqualThenExactAtNextSet x i t) =
      (1 - law.maskEventMass (lowestMaskEvent i)) *
        finiteTrajectorySetWeight (law.transition leadingOnesReal) t x
          (leadingOnesFiniteScoreLevelAtHorizonSet x i t) := by
  classical
  let P : TransitionMatrix (BitString n) := law.transition leadingOnesReal
  have hP : IsStochastic P := law.transition_stochastic leadingOnesReal
  have hrow (z : BitString n) (hz : leadingOnes z = i.val) :
      finiteEventMass (P z) (fun y => leadingOnes y = i.val) =
        1 - law.maskEventMass (lowestMaskEvent i) := by
    have hpart := finiteEventMass_add_compl (P z) (fun y => leadingOnes y = i.val)
    have hexit := leadingOnes_exactLevel_exitMass_eq law z i hz
    change finiteEventMass (P z) (fun y => leadingOnes y ≠ i.val) =
      law.maskEventMass (lowestMaskEvent i) at hexit
    rw [hP.2 z, hexit] at hpart
    linarith
  change finiteTrajectorySetWeight P (t + 1) x (leadingOnesFiniteEqualThenExactAtNextSet x i t) =
    (1 - law.maskEventMass (lowestMaskEvent i)) *
      finiteTrajectorySetWeight P t x (leadingOnesFiniteScoreLevelAtHorizonSet x i t)
  unfold finiteTrajectorySetWeight
  rw [sum_finiteTrajectory_snoc, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pref _
  by_cases hlevel : leadingOnes (finiteTrajectoryEndpoint x t pref) = i.val
  · calc
      (∑ y : BitString n, if Fin.snoc pref y ∈ leadingOnesFiniteEqualThenExactAtNextSet x i t then
          finiteTrajectoryWeight P (t + 1) x (Fin.snoc pref y) else 0) =
          ∑ y : BitString n, if leadingOnes y = i.val then
            finiteTrajectoryWeight P t x pref * P (finiteTrajectoryEndpoint x t pref) y else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [finiteTrajectoryWeight_snoc P]
        simp only [leadingOnesFiniteEqualThenExactAtNextSet, Set.mem_setOf_eq,
          Fin.init_snoc, finiteTrajectoryEndpoint_snoc, hlevel, true_and]
      _ = finiteTrajectoryWeight P t x pref *
          finiteEventMass (P (finiteTrajectoryEndpoint x t pref)) (fun y => leadingOnes y = i.val) := by
        unfold finiteEventMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : leadingOnes y = i.val <;> simp [hy]
      _ = finiteTrajectoryWeight P t x pref * (1 - law.maskEventMass (lowestMaskEvent i)) := by
        rw [hrow _ hlevel]
      _ = (1 - law.maskEventMass (lowestMaskEvent i)) *
          (if pref ∈ leadingOnesFiniteScoreLevelAtHorizonSet x i t then
            finiteTrajectoryWeight P t x pref else 0) := by
        simp [leadingOnesFiniteScoreLevelAtHorizonSet, hlevel, mul_comm]
  · simp [leadingOnesFiniteEqualThenExactAtNextSet, leadingOnesFiniteScoreLevelAtHorizonSet, hlevel]

/-- Genuine occupation under the original unary kernel is its actual
first-crossing/geometric-residence convolution, with no assumed Markov lift. -/
theorem leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (law : StaticUnaryUnbiasedMutation n) (x : BitString n) (i : Fin n) (t : ℕ) :
    transitionTrajectoryMeasure (law.transition leadingOnesReal)
        (law.transition_stochastic leadingOnesReal) x (leadingOnesScoreLevelAtTimeSet x i t) =
      ∑ s ∈ Finset.range (t + 1), transitionTrajectoryMeasure (law.transition leadingOnesReal)
          (law.transition_stochastic leadingOnesReal) x (leadingOnesTrajectoryFirstCrossingExactSet i x s) *
        (ENNReal.ofReal (1 - law.maskEventMass (lowestMaskEvent i))) ^ (t - s) := by
  classical
  let P : TransitionMatrix (BitString n) := law.transition leadingOnesReal
  let hP : IsStochastic P := law.transition_stochastic leadingOnesReal
  let μ := transitionTrajectoryMeasure P hP x
  let occupation : ℕ → ENNReal := fun k => μ (leadingOnesScoreLevelAtTimeSet x i k)
  let entry : ℕ → ENNReal := fun k => μ (leadingOnesTrajectoryFirstCrossingExactSet i x k)
  let stay : ENNReal := ENNReal.ofReal (1 - law.maskEventMass (lowestMaskEvent i))
  have hstay0 : 0 ≤ 1 - law.maskEventMass (lowestMaskEvent i) :=
    sub_nonneg.mpr (leadingOnes_unary_hazard_le_one law i)
  have hae : ∀ᵐ path ∂μ, IsPotentialNonincreasingAlong leadingOnesPotential x path :=
    transitionTrajectoryMeasure_ae_potentialNonincreasing_of_support P hP leadingOnesPotential
      (leadingOnes_unary_monotone_support law) x
  have hzero : occupation 0 = entry 0 := by
    apply measure_congr
    exact Filter.Eventually.of_forall (fun path => by
      change (leadingOnes (transitionTrajectoryState x path 0) = i.val) =
        (path ∈ leadingOnesTrajectoryFirstCrossingExactSet i x 0)
      apply propext
      rw [mem_leadingOnesTrajectoryFirstCrossingExactSet_iff]
      simp)
  have hstep (k : ℕ) : occupation (k + 1) = entry (k + 1) + stay * occupation k := by
    have hpartition : μ (leadingOnesScoreLevelAtTimeSet x i (k + 1)) =
        μ (leadingOnesBelowThenExactAtNextSet x i k) + μ (leadingOnesEqualThenExactAtNextSet x i k) := by
      have hcong : μ (leadingOnesScoreLevelAtTimeSet x i (k + 1)) =
          μ (leadingOnesBelowThenExactAtNextSet x i k ∪ leadingOnesEqualThenExactAtNextSet x i k) := by
        apply measure_congr
        filter_upwards [hae] with path hmono
        exact propext (leadingOnes_scoreLevelAtTime_succ_iff_below_or_equalThenExact_of_nonincreasing
          x i k path hmono)
      rw [hcong]
      exact MeasureTheory.measure_union'
        (disjoint_leadingOnesBelowThenExactAtNextSet_equalThenExactAtNextSet x i k)
        (measurableSet_leadingOnesBelowThenExactAtNextSet x i k)
    have hentry : μ (leadingOnesBelowThenExactAtNextSet x i k) =
        μ (leadingOnesTrajectoryFirstCrossingExactSet i x (k + 1)) := by
      symm
      apply measure_congr
      filter_upwards [hae] with path hmono
      exact propext (leadingOnes_firstCrossingExact_succ_iff_belowThenExact_of_nonincreasing x i k path hmono)
    have hscore : μ (leadingOnesScoreLevelAtTimeSet x i k) = ENNReal.ofReal
        (finiteTrajectorySetWeight P k x (leadingOnesFiniteScoreLevelAtHorizonSet x i k)) := by
      rw [leadingOnesScoreLevelAtTimeSet_eq_preimage_finiteHorizon]
      rw [proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure P hP x k
        (leadingOnesFiniteScoreLevelAtHorizonSet x i k)
        ((leadingOnesFiniteScoreLevelAtHorizonSet x i k).to_countable.measurableSet)]
      exact finiteTrajectoryMeasure_apply_eq_ofReal_setWeight P hP k x
        (leadingOnesFiniteScoreLevelAtHorizonSet x i k)
    have hsame : μ (leadingOnesEqualThenExactAtNextSet x i k) =
        stay * μ (leadingOnesScoreLevelAtTimeSet x i k) := by
      rw [leadingOnesEqualThenExactAtNextSet_eq_preimage_finiteHorizon]
      rw [proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure P hP x (k + 1)
        (leadingOnesFiniteEqualThenExactAtNextSet x i k)
        ((leadingOnesFiniteEqualThenExactAtNextSet x i k).to_countable.measurableSet)]
      rw [finiteTrajectoryMeasure_apply_eq_ofReal_setWeight,
        leadingOnes_unary_finiteSameLevel_factor law x i k, ENNReal.ofReal_mul hstay0]
      change stay * ENNReal.ofReal (finiteTrajectorySetWeight P k x
        (leadingOnesFiniteScoreLevelAtHorizonSet x i k)) = stay * μ (leadingOnesScoreLevelAtTimeSet x i k)
      rw [hscore]
    change μ (leadingOnesScoreLevelAtTimeSet x i (k + 1)) =
      μ (leadingOnesTrajectoryFirstCrossingExactSet i x (k + 1)) + stay * μ (leadingOnesScoreLevelAtTimeSet x i k)
    rw [hpartition, hentry, hsame]
  exact scalarRenewalRecurrence_eq_convolution entry occupation stay ⟨hzero, hstep⟩ t

/-- Total actual occupation is actual eventual entry mass times mean residence.
The hazard is proved positive from singleton mass, including the q=1 endpoint. -/
theorem leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (law : StaticUnaryUnbiasedMutation n) (hp : 0 < law.oneBitMass) (x : BitString n) (i : Fin n) :
    (∑' t : ℕ, transitionTrajectoryMeasure (law.transition leadingOnesReal)
      (law.transition_stochastic leadingOnesReal) x (leadingOnesScoreLevelAtTimeSet x i t)) =
      (∑' s : ℕ, transitionTrajectoryMeasure (law.transition leadingOnesReal)
        (law.transition_stochastic leadingOnesReal) x (leadingOnesTrajectoryFirstCrossingExactSet i x s)) *
          ENNReal.ofReal ((law.maskEventMass (lowestMaskEvent i))⁻¹) := by
  classical
  let q : ℝ := law.maskEventMass (lowestMaskEvent i)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmem : ({i} : MutationMask n) ∈ lowestMaskEvent i := by
    apply (mem_lowestMaskEvent_iff i ({i} : MutationMask n)).2
    constructor
    · simp
    · intro j hj
      have hji : j = i := Finset.mem_singleton.mp hj
      subst j
      exact le_rfl
  have hsingle : 0 < law.weight ({i} : MutationMask n) := by
    rw [law.singletonWeight_eq_oneBitMass_div hn i]
    exact div_pos hp hnR
  have hqpos : 0 < q := lt_of_lt_of_le hsingle
    (law.singletonWeight_le_maskEventMass (lowestMaskEvent i) i hmem)
  have hqle : q ≤ 1 := leadingOnes_unary_hazard_le_one law i
  have hstay0 : 0 ≤ 1 - q := sub_nonneg.mpr hqle
  have hdiff : 1 - ENNReal.ofReal (1 - q) = ENNReal.ofReal q := by
    calc
      1 - ENNReal.ofReal (1 - q) = ENNReal.ofReal ((1 : ℝ) - (1 - q)) := by
        simpa using (ENNReal.ofReal_sub (1 : ℝ) hstay0).symm
      _ = ENNReal.ofReal q := by congr 1; ring
  have hgeom : (∑' j : ℕ, (ENNReal.ofReal (1 - q)) ^ j) = ENNReal.ofReal q⁻¹ := by
    calc
      (∑' j : ℕ, (ENNReal.ofReal (1 - q)) ^ j) = (1 - ENNReal.ofReal (1 - q))⁻¹ := ENNReal.tsum_geometric _
      _ = (ENNReal.ofReal q)⁻¹ := by rw [hdiff]
      _ = ENNReal.ofReal q⁻¹ := (ENNReal.ofReal_inv_of_pos hqpos).symm
  have htotal := proposed_ennreal_trueOccupation_total_of_firstEntryConvolution
    (fun t : ℕ => transitionTrajectoryMeasure (law.transition leadingOnesReal)
      (law.transition_stochastic leadingOnesReal) x (leadingOnesScoreLevelAtTimeSet x i t))
    (fun s : ℕ => transitionTrajectoryMeasure (law.transition leadingOnesReal)
      (law.transition_stochastic leadingOnesReal) x (leadingOnesTrajectoryFirstCrossingExactSet i x s))
    (ENNReal.ofReal (1 - q)) (fun t => leadingOnes_exactLevelMeasure_eq_firstCrossingConvolution law x i t)
  rw [hgeom] at htotal
  exact htotal

/-- Actual uniform-start expected level occupation is half the mean residence,
including the success-probability-one endpoint. -/
theorem leadingOnes_uniformExactLevelOccupationTotal_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (law : StaticUnaryUnbiasedMutation n) (hp : 0 < law.oneBitMass) (i : Fin n) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) * (∑ x : BitString n, ∑' t : ℕ,
      transitionTrajectoryMeasure (law.transition leadingOnesReal)
        (law.transition_stochastic leadingOnesReal) x (leadingOnesScoreLevelAtTimeSet x i t)) =
      ENNReal.ofReal (1 / (2 * law.maskEventMass (lowestMaskEvent i))) := by
  classical
  haveI : Nonempty (BitString n) := ⟨fun _ => false⟩
  let P : TransitionMatrix (BitString n) := law.transition leadingOnesReal
  let hP : IsStochastic P := law.transition_stochastic leadingOnesReal
  let μ : BitString n → Measure (ℕ → BitString n) := fun x => transitionTrajectoryMeasure P hP x
  let c : ENNReal := (Fintype.card (BitString n) : ENNReal)⁻¹
  let R : ENNReal := ENNReal.ofReal ((law.maskEventMass (lowestMaskEvent i))⁻¹)
  have hcardReal : 0 < (Fintype.card (BitString n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BitString n))
  have hfixed (x : BitString n) (t : ℕ) : μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t) =
      ENNReal.ofReal (finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingExactSet i x t)) := by
    change transitionTrajectoryMeasure P hP x
      (transitionTrajectoryTail t ⁻¹' leadingOnesFiniteFirstCrossingExactSet i x t) = _
    rw [proposed_transitionTrajectoryMeasure_finiteCylinder_eq_finiteMeasure P hP x t
      (leadingOnesFiniteFirstCrossingExactSet i x t) (measurableSet_leadingOnesFiniteFirstCrossingExactSet i x)]
    exact finiteTrajectoryMeasure_apply_eq_ofReal_setWeight P hP t x
      (leadingOnesFiniteFirstCrossingExactSet i x t)
  have hfinite (t : ℕ) : c * (∑ x : BitString n, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)) =
      ENNReal.ofReal (((Fintype.card (BitString n) : ℝ)⁻¹) *
        (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
          finiteTrajectoryWeight P t h.1 h.2 else 0)) := by
    have hprod : (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
        finiteTrajectoryWeight P t h.1 h.2 else 0) =
        ∑ x : BitString n, finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingExactSet i x t) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro path _
      simp only [leadingOnesFiniteFirstCrossingExactSet, Set.mem_setOf_eq]
      split_ifs <;> rfl
    symm
    rw [hprod, ENNReal.ofReal_mul (inv_nonneg.mpr hcardReal.le), ENNReal.ofReal_inv_of_pos hcardReal,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => finiteTrajectorySetWeight_nonneg P hP t x
        (leadingOnesFiniteFirstCrossingExactSet i x t))]
    simp only [ENNReal.ofReal_natCast]
    change c * (∑ x : BitString n, ENNReal.ofReal
      (finiteTrajectorySetWeight P t x (leadingOnesFiniteFirstCrossingExactSet i x t))) =
      c * (∑ x : BitString n, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t))
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact (hfixed x t).symm
  have hhalf : c * (∑ x : BitString n, ∑' t : ℕ,
      μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)) = ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      c * (∑ x : BitString n, ∑' t : ℕ, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)) =
          c * (∑' t : ℕ, ∑ x : BitString n, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)) := by
        congr 1
        simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun (x : BitString n) (t : ℕ) =>
          μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)))
      _ = ∑' t : ℕ, c * (∑ x : BitString n, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x t)) :=
        ENNReal.tsum_mul_left.symm
      _ = ∑' t : ℕ, ENNReal.ofReal (((Fintype.card (BitString n) : ℝ)⁻¹) *
          (∑ h : LeadingOnesFiniteHistory n t, if leadingOnesFirstCrossingExact i h then
            finiteTrajectoryWeight P t h.1 h.2 else 0)) := tsum_congr hfinite
      _ = ENNReal.ofReal (1 / 2 : ℝ) := leadingOnes_uniformEventualExactEntry_eq_half law hp i
  have hoccupation (x : BitString n) : (∑' t : ℕ, μ x (leadingOnesScoreLevelAtTimeSet x i t)) =
      (∑' s : ℕ, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x s)) * R :=
    leadingOnes_exactLevelOccupationTotal_eq_entry_mul_meanResidence law hp x i
  change c * (∑ x : BitString n, ∑' t : ℕ, μ x (leadingOnesScoreLevelAtTimeSet x i t)) =
    ENNReal.ofReal (1 / (2 * law.maskEventMass (lowestMaskEvent i)))
  calc
    c * (∑ x : BitString n, ∑' t : ℕ, μ x (leadingOnesScoreLevelAtTimeSet x i t)) =
        c * (∑ x : BitString n, (∑' s : ℕ, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x s)) * R) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact hoccupation x
    _ = (c * (∑ x : BitString n, ∑' s : ℕ, μ x (leadingOnesTrajectoryFirstCrossingExactSet i x s))) * R := by
      rw [← Finset.sum_mul, mul_assoc]
    _ = ENNReal.ofReal (1 / 2 : ℝ) * R := by rw [hhalf]
    _ = ENNReal.ofReal (1 / (2 * law.maskEventMass (lowestMaskEvent i))) := by
      dsimp [R]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Exact uniform-start fixed-target runtime for the actual static unary law.
The zero target needs no progress hypothesis; positive targets retain all mutation
radii and the probability-one exit endpoint. Runtime counts mutation iterations. -/
theorem leadingOnes_unary_uniformFixedTarget_runtimeMean_eq {n : ℕ}
    [MeasurableSpace (BitString n)] [MeasurableSingletonClass (BitString n)]
    (law : StaticUnaryUnbiasedMutation n) (k : ℕ) (hk : k ≤ n)
    (hp : k = 0 ∨ 0 < law.oneBitMass) :
    ((Fintype.card (BitString n) : ENNReal)⁻¹) *
        (∑ x : BitString n, runtimeSup (law.transition leadingOnesReal)
          {y | k ≤ leadingOnes y} x) =
      ENNReal.ofReal (∑ i : Fin k,
        1 / (2 * law.maskEventMass (lowestMaskEvent (i.castLE hk)))) := by
  classical
  let P : TransitionMatrix (BitString n) := law.transition leadingOnesReal
  let hP : IsStochastic P := law.transition_stochastic leadingOnesReal
  let μ (x : BitString n) := transitionTrajectoryMeasure P hP x
  let c : ENNReal := (Fintype.card (BitString n) : ENNReal)⁻¹
  let mass (x : BitString n) (t : ℕ) (i : Fin k) : ENNReal :=
    μ x (leadingOnesScoreLevelAtTimeSet x (i.castLE hk) t)
  have habsorb (x : BitString n) : ∀ᵐ path ∂μ x, ∀ t : ℕ,
      transitionTrajectoryState x path t ∈ {y | k ≤ leadingOnes y} →
        transitionTrajectoryState x path (t + 1) ∈ {y | k ≤ leadingOnes y} := by
    filter_upwards [transitionTrajectoryMeasure_ae_potentialNonincreasing_of_support
      P hP leadingOnesPotential (leadingOnes_unary_monotone_support law) x] with path hm
    intro t ht
    have hm' := hm t
    have h0 := leadingOnes_le (transitionTrajectoryState x path t)
    have h1 := leadingOnes_le (transitionTrajectoryState x path (t + 1))
    change n - leadingOnes (transitionTrajectoryState x path (t + 1)) ≤
      n - leadingOnes (transitionTrajectoryState x path t) at hm'
    change k ≤ leadingOnes (transitionTrajectoryState x path t) at ht
    change k ≤ leadingOnes (transitionTrajectoryState x path (t + 1))
    omega
  have hpartition (x : BitString n) (t : ℕ) :
      μ x {path | leadingOnes (transitionTrajectoryState x path t) < k} =
        ∑ i : Fin k, mass x t i := by
    let L : Fin k → Set (ℕ → BitString n) :=
      fun i => {path | leadingOnes (transitionTrajectoryState x path t) = i.val}
    have hm (i : Fin k) : MeasurableSet (L i) :=
      (({y : BitString n | leadingOnes y = i.val} : Set (BitString n)).to_countable.measurableSet).preimage
        (measurable_transitionTrajectoryState_fixed x t)
    have hd : ((↑(Finset.univ : Finset (Fin k))) : Set (Fin k)).PairwiseDisjoint L := by
      intro i _ j _ hij
      apply Set.disjoint_left.mpr
      intro path hi hj
      exact hij (Fin.ext (hi.symm.trans hj))
    have hc : {path : ℕ → BitString n | leadingOnes (transitionTrajectoryState x path t) < k} =
        ⋃ i ∈ (Finset.univ : Finset (Fin k)), L i := by
      ext path
      constructor
      · intro ht
        exact Set.mem_iUnion.mpr ⟨⟨_, ht⟩, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hi
        change leadingOnes (transitionTrajectoryState x path t) = i.val at hi
        change leadingOnes (transitionTrajectoryState x path t) < k
        rw [hi]
        exact i.isLt
    rw [hc]
    exact MeasureTheory.measure_biUnion_finset (μ := μ x) (s := Finset.univ)
      (f := L) hd (by intro i _; exact hm i)
  have hruntime (x : BitString n) :
      runtimeSup P {y | k ≤ leadingOnes y} x = ∑' t : ℕ, ∑ i : Fin k, mass x t i := by
    rw [runtimeSup_eq_lintegral_transitionTrajectoryFirstHittingTime P _ hP x,
      proposed_aeAbsorbing_expectedHitting_eq_survivalTsum P hP _ x (habsorb x)]
    apply tsum_congr
    intro t
    simpa only [Set.mem_setOf_eq, not_le] using hpartition x t
  have hlevel (i : Fin k) : c * (∑ x : BitString n, ∑' t : ℕ, mass x t i) =
      ENNReal.ofReal (1 / (2 * law.maskEventMass (lowestMaskEvent (i.castLE hk)))) := by
    have hk0 : k ≠ 0 := by have hi := i.isLt; omega
    exact leadingOnes_uniformExactLevelOccupationTotal_eq law (hp.resolve_left hk0) (i.castLE hk)
  calc
    _ = c * (∑ x : BitString n, ∑' t : ℕ, ∑ i : Fin k, mass x t i) := by
      congr 1
      exact Finset.sum_congr rfl (fun x _ => hruntime x)
    _ = c * (∑ x : BitString n, ∑ i : Fin k, ∑' t : ℕ, mass x t i) := by
      congr 1
      exact Finset.sum_congr rfl (fun x _ => proposed_ennreal_timeLevel_sum_swap (mass x))
    _ = ∑ i : Fin k, c * (∑ x : BitString n, ∑' t : ℕ, mass x t i) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i : Fin k, ENNReal.ofReal (1 / (2 * law.maskEventMass (lowestMaskEvent (i.castLE hk)))) :=
      Finset.sum_congr rfl (fun i _ => hlevel i)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) (law.maskEventMass_nonneg _)))).symm

end StaticUnaryUnbiasedMutation
end ECRuntime
