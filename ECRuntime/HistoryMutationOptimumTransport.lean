import ECRuntime.LinearPotential
import ECRuntime.UniformMutationExact
import ECRuntime.HistoryMutationUniformInitialization
import ECRuntime.Objective
import ECRuntime.NatTailToStochasticDomination

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory Preorder
namespace ECRuntime

/-! P10: actual history-query avoidance transported to an arbitrary target
by XOR, including every initialization horizon. -/

/-- Translate a search point by a fixed target using coordinatewise XOR. -/
def bitStringXor {n : ℕ} (z x : BitString n) : BitString n := fun i => Bool.xor (z i) (x i)

/-- XOR translation is its own inverse. -/
private theorem bitStringXor_involutive {n : ℕ} (z x : BitString n) :
    bitStringXor z (bitStringXor z x) = x := by
  funext i
  change Bool.xor (z i) (Bool.xor (z i) (x i)) = x i
  cases z i <;> cases x i <;> rfl

/-- XOR is a bijection of the actual finite search space. -/
private def bitStringXorEquiv {n : ℕ} (z : BitString n) : BitString n ≃ BitString n where
  toFun := bitStringXor z
  invFun := bitStringXor z
  left_inv := bitStringXor_involutive z
  right_inv := bitStringXor_involutive z

/-- Mutation uses the identical mask after XOR translation. -/
private theorem bitStringXor_mutate {n : ℕ} (z x : BitString n) (M : MutationMask n) :
    bitStringXor z (mutateWithMask x M) = mutateWithMask (bitStringXor z x) M := by
  funext i
  cases hz : z i <;> cases hx : x i <;> by_cases hi : i ∈ M <;>
    simp [bitStringXor, mutateWithMask, flipBit, hz, hx, hi]

/-- Zero one-count characterizes the actual zero point. -/
theorem oneCount_zero_iff_point {n : ℕ} (x : BitString n) :
    oneCount x = 0 ↔ x = allZeros n := by
  constructor
  · intro hx
    funext i
    change x i = false
    have hle : bitValue (x i) ≤ oneCount x :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (bitValue (x j))) (Finset.mem_univ i)
    rw [hx] at hle
    cases hb : x i <;> simp_all
  · rintro rfl
    exact oneCount_allZeros n

/-- Positive translated count is exactly avoidance of the original target. -/
private theorem bitStringXor_count_pos {n : ℕ} (z x : BitString n) :
    0 < oneCount (bitStringXor z x) ↔ x ≠ z := by
  have hz0 : bitStringXor z (allZeros n) = z := by
    funext i
    change Bool.xor (z i) false = z i
    cases z i <;> rfl
  have hzz : bitStringXor z z = allZeros n := by
    funext i
    change Bool.xor (z i) (z i) = false
    cases z i <;> rfl
  have heq : bitStringXor z x = allZeros n ↔ x = z := by
    constructor
    · intro h
      have ht := congrArg (bitStringXor z) h
      simpa only [bitStringXor_involutive, hz0] using ht
    · rintro rfl
      exact hzz
  rw [Nat.pos_iff_ne_zero]
  exact not_congr ((oneCount_zero_iff_point (bitStringXor z x)).trans heq)

/-- Pull the entire history-dependent parent policy back through XOR.
Selection still uses the same historical index probabilities. -/
noncomputable def xorHistoryMutationPolicy {n : ℕ} (z : BitString n)
    (π : MutationHistoryParentPolicy n) : MutationHistoryParentPolicy n where
  weight := fun h i => π.weight (fun j => bitStringXor z (h j)) i
  nonneg := fun h i => π.nonneg (fun j => bitStringXor z (h j)) i
  sum_eq_one := fun h => π.sum_eq_one (fun j => bitStringXor z (h j))

/-- The actual raw mutation pushforward is conjugate under the target bijection. -/
private theorem mutationPushforward_xor {n : ℕ} (z x y : BitString n) (p : ℝ) :
    pushforwardWeight (mutationMaskWeight p) (mutateWithMask (bitStringXor z x)) (bitStringXor z y) =
      pushforwardWeight (mutationMaskWeight p) (mutateWithMask x) y := by
  classical
  unfold pushforwardWeight
  apply Finset.sum_congr rfl
  intro M _
  rw [← bitStringXor_mutate]
  have heq : bitStringXor z (mutateWithMask x M) = bitStringXor z y ↔ mutateWithMask x M = y :=
    (bitStringXorEquiv z).injective.eq_iff
  simp only [heq]

/-- Actual offspring rows, including full-history parent selection, commute
with XOR without an assumed stochastic-order or trajectory certificate. -/
theorem historyMutationOffspringWeight_xor {n m : ℕ} (π : MutationHistoryParentPolicy n)
    (z : BitString n) (p : ℝ) (h : Fin (m + 1) → BitString n) (y : BitString n) :
    historyMutationOffspringWeight (xorHistoryMutationPolicy z π) p
        (fun j => bitStringXor z (h j)) (bitStringXor z y) =
      historyMutationOffspringWeight π p h y := by
  classical
  simp only [historyMutationOffspringWeight, xorHistoryMutationPolicy, bitStringXor_involutive]
  apply Finset.sum_congr rfl
  intro i _
  rw [mutationPushforward_xor]

/-- Avoid a specified target at every query through index N, including query zero. -/
def historyMutationTargetAvoidanceEvent {n : ℕ} (z : BitString n) (N : ℕ) : Set (ℕ → BitString n) :=
  frestrictLe N ⁻¹' {H | ∀ i : Finset.Iic N, H i ≠ z}

/-- Target avoidance is a measurable finite-prefix cylinder. -/
private theorem measurableSet_historyMutationTargetAvoidanceEvent {n : ℕ} (z : BitString n) (N : ℕ) :
    MeasurableSet (historyMutationTargetAvoidanceEvent z N) :=
  ({H : (i : Finset.Iic N) → BitString n | ∀ i, H i ≠ z}).to_countable.measurableSet.preimage
    (measurable_frestrictLe N)

/-- For horizons within the fixed prefix, target avoidance is deterministically
the zero-avoidance event of the translated supplied queries. -/
private theorem historyMutation_prefix_target_xor {n m N : ℕ} (π : MutationHistoryParentPolicy n)
    (z : BitString n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) (hN : N ≤ m) :
    historyMutationTrajectoryMeasure π hp0 hp1 h (historyMutationTargetAvoidanceEvent z N) =
      historyMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1
        (fun j => bitStringXor z (h j)) (historyMutationAvoidanceEvent n N) := by
  let A : Set ((i : Finset.Iic N) → BitString n) := {H | ∀ i, H i ≠ z}
  have hsA : MeasurableSet A := A.to_countable.measurableSet
  have hsB : MeasurableSet (mutationPositivePrefix n N) :=
    (mutationPositivePrefix n N).to_countable.measurableSet
  change historyMutationTrajectoryMeasure π hp0 hp1 h (frestrictLe N ⁻¹' A) =
    historyMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1
      (fun j => bitStringXor z (h j)) (frestrictLe N ⁻¹' mutationPositivePrefix n N)
  rw [← Measure.map_apply (measurable_frestrictLe (X := fun _ : ℕ => BitString n) N) hsA,
    ← Measure.map_apply (measurable_frestrictLe (X := fun _ : ℕ => BitString n) N) hsB,
    historyMutationTrajectoryMeasure_map_prefix π hp0 hp1 h hN,
    historyMutationTrajectoryMeasure_map_prefix (xorHistoryMutationPolicy z π) hp0 hp1
      (fun j => bitStringXor z (h j)) hN]
  have hc : (fun i : Finset.Iic N =>
      h ⟨i.val, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp i.property) hN)⟩) ∈ A ↔
      (fun i : Finset.Iic N => bitStringXor z
        (h ⟨i.val, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp i.property) hN)⟩)) ∈
          mutationPositivePrefix n N := by
    change (∀ i : Finset.Iic N, _ ≠ z) ↔ ∀ i : Finset.Iic N, 0 < oneCount (bitStringXor z _)
    exact forall_congr' (fun _ => (bitStringXor_count_pos z _).symm)
  by_cases ha : (fun i : Finset.Iic N =>
      h ⟨i.val, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp i.property) hN)⟩) ∈ A
  · have hb := hc.1 ha
    simp [ha, hb]
  · have hb := mt hc.2 ha
    simp [ha, hb]

/-- Translating a complete history commutes with appending the next actual query. -/
private theorem bitStringXor_snoc {n m : ℕ} (z : BitString n)
    (h : Fin (m + 1) → BitString n) (y : BitString n) :
    (fun j => bitStringXor z ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n) j)) =
      Fin.snoc (fun j => bitStringXor z (h j)) (bitStringXor z y) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

/-- Actual finite-horizon target cylinders are transported by the actual query
row at every subsequent mutation, not postulated from a surrogate recursion. -/
private theorem historyMutation_future_target_xor {n : ℕ} (π : MutationHistoryParentPolicy n)
    (z : BitString n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t m (h : Fin (m + 1) → BitString n),
      historyMutationTrajectoryMeasure π hp0 hp1 h (historyMutationTargetAvoidanceEvent z (m + t)) =
        historyMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1
          (fun j => bitStringXor z (h j)) (historyMutationAvoidanceEvent n (m + t)) := by
  intro t
  induction t with
  | zero => intro m h; exact historyMutation_prefix_target_xor π z hp0 hp1 h le_rfl
  | succ t ih =>
    intro m h
    have ht : m + (t + 1) = (m + 1) + t := by omega
    rw [ht, historyMutationTrajectoryMeasure_step π hp0 hp1 h _
      (measurableSet_historyMutationTargetAvoidanceEvent z _),
      historyMutationTrajectoryMeasure_step (xorHistoryMutationPolicy z π) hp0 hp1
        (fun j => bitStringXor z (h j)) _ (measurableSet_historyMutationAvoidanceEvent n _)]
    refine Fintype.sum_equiv (bitStringXorEquiv z) _ _ ?_
    intro y
    change ENNReal.ofReal (historyMutationOffspringWeight π p h y) * _ =
      ENNReal.ofReal (historyMutationOffspringWeight (xorHistoryMutationPolicy z π) p
        (fun j => bitStringXor z (h j)) (bitStringXor z y)) * _
    rw [historyMutationOffspringWeight_xor]
    apply congrArg (fun r : ENNReal => ENNReal.ofReal (historyMutationOffspringWeight π p h y) * r)
    simpa only [bitStringXor_snoc, bitStringXorEquiv, Equiv.coe_fn_mk] using
      ih (m + 1) (Fin.snoc h y)

/-- Actual avoidance of an arbitrary target equals actual zero-avoidance under
the transported full-history policy, for every prefix and every query horizon. -/
theorem historyMutationTrajectory_avoidance_xor {n m : ℕ} (π : MutationHistoryParentPolicy n)
    (z : BitString n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) (N : ℕ) :
    historyMutationTrajectoryMeasure π hp0 hp1 h (historyMutationTargetAvoidanceEvent z N) =
      historyMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1
        (fun j => bitStringXor z (h j)) (historyMutationAvoidanceEvent n N) := by
  by_cases hN : N ≤ m
  · exact historyMutation_prefix_target_xor π z hp0 hp1 h hN
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ N by omega)
    exact historyMutation_future_target_xor π z hp0 hp1 t m h

/-- XOR is a bijection of complete ordered initialization tuples, retaining repetitions. -/
private def bitStringXorHistoryEquiv {n m : ℕ} (z : BitString n) :
    (Fin (m + 1) → BitString n) ≃ (Fin (m + 1) → BitString n) where
  toFun := fun h j => bitStringXor z (h j)
  invFun := fun h j => bitStringXor z (h j)
  left_inv := by intro h; funext j; exact bitStringXor_involutive z (h j)
  right_inv := by intro h; funext j; exact bitStringXor_involutive z (h j)

/-- Under iid uniform initialization, every actual history mutation policy
avoids an arbitrary fixed target at least as long as the OneMax comparator. -/
theorem uniformHistoryMutationTrajectory_arbitraryTarget_comparison {n : ℕ}
    (π : MutationHistoryParentPolicy n) (z : BitString n) {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m N : ℕ) :
    uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m
        (historyMutationAvoidanceEvent n N) ≤
      uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m (historyMutationTargetAvoidanceEvent z N) := by
  classical
  have htransfer : uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m
      (historyMutationTargetAvoidanceEvent z N) =
      uniformHistoryMutationTrajectoryMeasure (xorHistoryMutationPolicy z π) hp0 hp1 m
        (historyMutationAvoidanceEvent n N) := by
    simp only [uniformHistoryMutationTrajectoryMeasure, Measure.smul_apply,
      Measure.finsetSum_apply, smul_eq_mul]
    apply congrArg (fun r : ENNReal => (Fintype.card (Fin (m + 1) → BitString n) : ENNReal)⁻¹ * r)
    refine Fintype.sum_equiv (bitStringXorHistoryEquiv z) _ _ ?_
    intro h
    exact historyMutationTrajectory_avoidance_xor π z hp0 hp1 h N
  rw [htransfer]
  exact uniformHistoryMutationTrajectory_avoidance_comparison (xorHistoryMutationPolicy z π)
    hp0 hpHalf hp1 m N

/-- Evaluated queries through the first target occurrence: the initial query
counts as evaluation one, and never hitting gives infinity. -/
noncomputable def historyMutationTargetEvaluationCount {n : ℕ}
    (z : BitString n) (path : ℕ → BitString n) : ENNReal := by
  classical
  exact transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path + 1

/-- Explicit least-query semantics, including the successful evaluation. -/
theorem historyMutationTargetEvaluationCount_eq_find {n : ℕ} (z : BitString n)
    (path : ℕ → BitString n) :
    historyMutationTargetEvaluationCount z path =
      if h : ∃ k : ℕ, path k = z then ((Nat.find h + 1 : ℕ) : ENNReal) else ⊤ := by
  classical
  have hstate (k : ℕ) : transitionTrajectoryState (path 0) path k = path k := by
    cases k <;> rfl
  unfold historyMutationTargetEvaluationCount transitionTrajectoryFirstHittingTime
  simp only [hstate, Set.mem_singleton_iff]
  split_ifs <;> simp

/-- The actual first-target evaluation count is measurable. -/
@[fun_prop] theorem measurable_historyMutationTargetEvaluationCount {n : ℕ} (z : BitString n) :
    Measurable (historyMutationTargetEvaluationCount z) := by
  classical
  have hsum : (fun path : ℕ → BitString n => ∑ x : BitString n,
      if path 0 = x then transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) x path + 1 else 0) =
      historyMutationTargetEvaluationCount z := by
    funext path
    simp [historyMutationTargetEvaluationCount]
  rw [← hsum]
  exact Finset.measurable_sum Finset.univ (by
    intro x _
    have hset : MeasurableSet {path : ℕ → BitString n | path 0 = x} :=
      (measurableSet_singleton x).preimage (measurable_pi_apply (0 : ℕ))
    exact Measurable.ite hset
      ((measurable_transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) x).add measurable_const)
      measurable_const)

/-- Actual evaluation counts are natural numbers or infinity. -/
theorem isNatOrTopValued_historyMutationTargetEvaluationCount {n : ℕ} (z : BitString n) :
    IsNatOrTopValued (historyMutationTargetEvaluationCount z) := by
  classical
  intro path
  rcases isNatOrTopValued_transitionTrajectoryFirstHittingTime
      ({z} : Set (BitString n)) (path 0) path with htop | ⟨k, hk⟩
  · left
    simp [historyMutationTargetEvaluationCount, htop]
  · right
    refine ⟨k + 1, ?_⟩
    simp [historyMutationTargetEvaluationCount, hk, Nat.cast_add]

/-- Avoidance through query index N is the strict tail above N+1 evaluated
queries, including horizons within initialization. -/
theorem runtimeTailEvent_historyMutationTargetEvaluationCount_succ {n : ℕ}
    (z : BitString n) (N : ℕ) :
    runtimeTailEvent (historyMutationTargetEvaluationCount z) ((N + 1 : ℕ) : ENNReal) =
      historyMutationTargetAvoidanceEvent z N := by
  classical
  ext path
  change ((N + 1 : ℕ) : ENNReal) < historyMutationTargetEvaluationCount z path ↔
    ∀ j : Finset.Iic N, path j.val ≠ z
  rw [historyMutationTargetEvaluationCount, Nat.cast_add, Nat.cast_one,
    ENNReal.add_lt_add_iff_right (by norm_num : (1 : ENNReal) ≠ ⊤)]
  have hstate (k : ℕ) : transitionTrajectoryState (path 0) path k = path k := by
    cases k <;> rfl
  have hsurvival : (N : ENNReal) <
      transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path ↔
        ∀ j : ℕ, j ≤ N → path j ≠ z := by
    simpa only [compl_compl, Set.mem_compl_iff, Set.mem_singleton_iff, hstate] using
      (natCast_lt_transitionTrajectoryFirstHittingTime_compl_iff
        (({z} : Set (BitString n))ᶜ) (path 0) path N)
  rw [hsurvival]
  constructor
  · intro hall j
    exact hall j.val (Finset.mem_Iic.mp j.property)
  · intro hall j hj
    exact hall ⟨j, Finset.mem_Iic.mpr hj⟩

/-- Every query runtime includes at least one evaluated query. -/
private theorem historyMutationTargetEvaluationCount_zero_tail {n : ℕ} (z : BitString n) :
    runtimeTailEvent (historyMutationTargetEvaluationCount z) 0 = Set.univ := by
  classical
  ext path
  change (0 : ENNReal) < historyMutationTargetEvaluationCount z path ↔ True
  constructor
  · intro _
    trivial
  · intro _
    have hle : (1 : ENNReal) ≤ historyMutationTargetEvaluationCount z path := by
      unfold historyMutationTargetEvaluationCount
      exact le_add_of_nonneg_left bot_le
    exact lt_of_lt_of_le (by norm_num) hle

/-- Zero-target avoidance is exactly the existing positive-count cylinder. -/
private theorem historyMutationTargetAvoidanceEvent_zero_eq {n : ℕ} (N : ℕ) :
    historyMutationTargetAvoidanceEvent (allZeros n) N = historyMutationAvoidanceEvent n N := by
  ext path
  change (∀ j : Finset.Iic N, path j.val ≠ allZeros n) ↔ ∀ j : Finset.Iic N, 0 < oneCount (path j.val)
  apply forall_congr'
  intro j
  exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point (path j.val)))).symm

/-- Actual first-target evaluation-count stochastic domination under shared
iid uniform initialization, for any history policy and any target. -/
theorem uniformHistoryMutationTargetEvaluationCount_stochasticallyDominated {n : ℕ}
    (π : MutationHistoryParentPolicy n) (z : BitString n) {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m : ℕ) :
    StochasticallyDominated
      (uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m)
      (historyMutationTargetEvaluationCount (allZeros n))
      (uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m) (historyMutationTargetEvaluationCount z) := by
  apply stochasticallyDominated_of_natTailDominated_of_natOrTopValued
    (isNatOrTopValued_historyMutationTargetEvaluationCount (allZeros n))
    (isNatOrTopValued_historyMutationTargetEvaluationCount z)
  intro k
  cases k with
  | zero =>
    unfold runtimeTailMass
    simp [historyMutationTargetEvaluationCount_zero_tail]
  | succ N =>
    unfold runtimeTailMass
    rw [runtimeTailEvent_historyMutationTargetEvaluationCount_succ,
      runtimeTailEvent_historyMutationTargetEvaluationCount_succ, historyMutationTargetAvoidanceEvent_zero_eq]
    exact uniformHistoryMutationTrajectory_arbitraryTarget_comparison π z hp0 hpHalf hp1 m N

/-- The source's zero-based first-target query index is measurable. The
evaluation-count observable above is exactly this index plus one. -/
theorem measurable_historyMutationTargetQueryIndex {n : ℕ} (z : BitString n) :
    Measurable (fun path : ℕ → BitString n =>
      transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path) := by
  have hfun : (fun path : ℕ → BitString n => historyMutationTargetEvaluationCount z path - 1) =
      (fun path : ℕ → BitString n =>
        transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path) := by
    funext path
    unfold historyMutationTargetEvaluationCount
    exact ENNReal.add_sub_cancel_right (by norm_num : (1 : ENNReal) ≠ ⊤)
  rw [← hfun]
  exact (measurable_historyMutationTargetEvaluationCount z).sub measurable_const

/-- Literal zero-based query-index formulation of the source runtime comparison.
Both actual initialized history laws are used, including early initialization hits. -/
theorem uniformHistoryMutationTargetQueryIndex_stochasticallyDominated {n : ℕ}
    (π : MutationHistoryParentPolicy n) (z : BitString n) {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hp1 : p ≤ 1) (m : ℕ) :
    StochasticallyDominated
      (uniformHistoryMutationTrajectoryMeasure (minimumCountHistoryPolicy n) hp0 hp1 m)
      (fun path : ℕ → BitString n => transitionTrajectoryFirstHittingTime
        ({allZeros n} : Set (BitString n)) (path 0) path)
      (uniformHistoryMutationTrajectoryMeasure π hp0 hp1 m)
      (fun path : ℕ → BitString n => transitionTrajectoryFirstHittingTime
        ({z} : Set (BitString n)) (path 0) path) := by
  apply stochasticallyDominated_of_natTailDominated_of_natOrTopValued
  · intro path
    exact isNatOrTopValued_transitionTrajectoryFirstHittingTime
      ({allZeros n} : Set (BitString n)) (path 0) path
  · intro path
    exact isNatOrTopValued_transitionTrajectoryFirstHittingTime ({z} : Set (BitString n)) (path 0) path
  · intro N
    have hindexTail (a : BitString n) :
        runtimeTailEvent (fun path : ℕ → BitString n =>
          transitionTrajectoryFirstHittingTime ({a} : Set (BitString n)) (path 0) path) (N : ENNReal) =
          historyMutationTargetAvoidanceEvent a N := by
      ext path
      have he := Set.ext_iff.mp (runtimeTailEvent_historyMutationTargetEvaluationCount_succ a N) path
      simpa only [runtimeTailEvent, Set.mem_setOf_eq, historyMutationTargetEvaluationCount,
        Nat.cast_add, Nat.cast_one, ENNReal.add_lt_add_iff_right (by norm_num : (1 : ENNReal) ≠ ⊤)] using he
    unfold runtimeTailMass
    rw [hindexTail (allZeros n), hindexTail z, historyMutationTargetAvoidanceEvent_zero_eq]
    exact uniformHistoryMutationTrajectory_arbitraryTarget_comparison π z hp0 hpHalf hp1 m N


/-- Every actual history-selected mutation query hits any fixed target with
mass at most the no-flip probability when p<=1/2. This is the finite large-rate
mechanism, with no assumption about the chosen parent or its fitness. -/
theorem historyMutationOffspringWeight_target_le {n m : ℕ} {p : ℝ}
    (π : MutationHistoryParentPolicy n) (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (h : Fin (m + 1) → BitString n) (z : BitString n) :
    historyMutationOffspringWeight π p h z ≤ (1 - p) ^ n := by
  classical
  have hzero (ρ : MutationHistoryParentPolicy n) (H : Fin (m + 1) → BitString n) :
      historyMutationOffspringWeight ρ p H (allZeros n) ≤ (1 - p) ^ n := by
    have hpred (x : BitString n) : oneCount x ≤ 0 ↔ x = allZeros n := by
      rw [Nat.le_zero, oneCount_zero_iff_point]
    have hmask (M : MutationMask n) : oneCount (mutateWithMask (allZeros n) M) ≤ 0 ↔ M = ∅ := by
      rw [hpred]
      constructor
      · intro heq
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hh := congrFun heq i
        simp [mutateWithMask, hi, allZeros, flipBit] at hh
      · rintro rfl
        exact mutateWithMask_empty (allZeros n)
    have hmass : finiteEventMass (mutationMaskWeight p)
        (fun M : MutationMask n => oneCount (mutateWithMask (allZeros n) M) ≤ 0) = (1 - p) ^ n := by
      simp [finiteEventMass, hmask, mutationMaskWeight]
    have hleft : finiteEventMass (historyMutationOffspringWeight ρ p H)
        (fun x : BitString n => oneCount x ≤ 0) = historyMutationOffspringWeight ρ p H (allZeros n) := by
      simp [finiteEventMass, hpred]
    have h := (historySelectedMutation_oneCount_cdf_le_minimum ρ hp0 hpHalf H 0).trans
      (independentBitMutation_oneCount_cdf_antitone hp0 hpHalf (allZeros n)
        (H (historyMinimumCountIndex H)) (by simp) 0)
    rw [hleft, hmass] at h
    exact h
  have hzz : bitStringXor z z = allZeros n := by
    funext i
    change Bool.xor (z i) (z i) = false
    cases z i <;> rfl
  have heq := historyMutationOffspringWeight_xor π z p h z
  rw [hzz] at heq
  rw [← heq]
  exact hzero (xorHistoryMutationPolicy z π) (fun j => bitStringXor z (h j))


private theorem selectedAfterMask_xor {n : ℕ}
    (s : BitString n) (fitness : BitString n → ℝ) (x : BitString n) (M : MutationMask n) :
    selectedAfterMask (fun y => fitness (bitStringXor s y)) (bitStringXor s x) M =
      bitStringXor s (selectedAfterMask fitness x M) := by
  classical
  have hm : mutateWithMask (bitStringXor s x) M = bitStringXor s (mutateWithMask x M) :=
    (bitStringXor_mutate s x M).symm
  by_cases ha : fitness x ≤ fitness (mutateWithMask x M) <;>
    simp [selectedAfterMask, elitistSelect, hm, bitStringXor_involutive, ha]

/-- Actual elitist independent-bit kernel conjugacy, retaining ties and all rates. -/
theorem onePlusOneTransition_xor {n : ℕ} (s : BitString n)
    (fitness : BitString n → ℝ) (p : ℝ) (x y : BitString n) :
    onePlusOneTransition p (fun z => fitness (bitStringXor s z))
      (bitStringXor s x) (bitStringXor s y) = onePlusOneTransition p fitness x y := by
  classical
  unfold onePlusOneTransition pushforwardWeight
  apply Finset.sum_congr rfl
  intro M _
  rw [selectedAfterMask_xor]
  have he : bitStringXor s (selectedAfterMask fitness x M) = bitStringXor s y ↔
      selectedAfterMask fitness x M = y := (bitStringXorEquiv s).injective.eq_iff
  simp only [he]

private theorem finiteHorizonRuntime_equiv {n : ℕ}
    (e : BitString n ≃ BitString n) (P Q : TransitionMatrix (BitString n))
    (hPQ : ∀ x y, Q (e x) (e y) = P x y) (z : BitString n) :
    ∀ t x, finiteHorizonRuntime Q ({e z} : Set (BitString n)) t (e x) =
      finiteHorizonRuntime P ({z} : Set (BitString n)) t x := by
  classical
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      simp only [finiteHorizonRuntime, Set.mem_singleton_iff]
      by_cases hx : x = z
      · simp [hx]
      · have he : e x ≠ e z := fun h => hx (e.injective h)
        rw [if_neg he, if_neg hx]
        congr 1
        unfold expectedValueAfter
        symm
        refine Fintype.sum_equiv e _ _ ?_
        intro y
        rw [hPQ, ih]

private theorem finiteHorizonRuntime_xor {n : ℕ} (s : BitString n)
    (fitness : BitString n → ℝ) (p : ℝ) (z : BitString n) :
    ∀ t x, finiteHorizonRuntime (onePlusOneTransition p (fun y => fitness (bitStringXor s y)))
      ({bitStringXor s z} : Set (BitString n)) t (bitStringXor s x) =
    finiteHorizonRuntime (onePlusOneTransition p fitness) ({z} : Set (BitString n)) t x :=
  finiteHorizonRuntime_equiv (bitStringXorEquiv s) _ _
    (fun x y => onePlusOneTransition_xor s fitness p x y) z

/-- Exact actual extended runtime transport under a fixed target/sign XOR. -/
theorem onePlusOne_runtimeSup_xor {n : ℕ} (s : BitString n)
    (fitness : BitString n → ℝ) (p : ℝ) (z x : BitString n) :
    runtimeSup (onePlusOneTransition p (fun y => fitness (bitStringXor s y)))
      ({bitStringXor s z} : Set (BitString n)) (bitStringXor s x) =
    runtimeSup (onePlusOneTransition p fitness) ({z} : Set (BitString n)) x := by
  unfold runtimeSup
  apply iSup_congr
  intro t
  rw [finiteHorizonRuntime_xor]

/-- Uniform initialization transports by the same finite XOR bijection. -/
theorem onePlusOne_uniformRuntimeMean_xor {n : ℕ} (s : BitString n)
    (fitness : BitString n → ℝ) (p : ℝ) (z : BitString n) :
    ((2 : ENNReal) ^ n)⁻¹ * (∑ y : BitString n,
      runtimeSup (onePlusOneTransition p (fun x => fitness (bitStringXor s x)))
        ({bitStringXor s z} : Set (BitString n)) y) =
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p fitness) ({z} : Set (BitString n)) x) := by
  classical
  congr 1
  symm
  refine Fintype.sum_equiv (bitStringXorEquiv s) _ _ ?_
  intro x
  exact (onePlusOne_runtimeSup_xor s fitness p z x).symm

/-- Adding an objective constant leaves the actual selected kernel unchanged. -/
theorem onePlusOneTransition_add_const {n : ℕ}
    (fitness : BitString n → ℝ) (c p : ℝ) :
    onePlusOneTransition p (fun x => fitness x + c) = onePlusOneTransition p fitness := by
  funext x y
  unfold onePlusOneTransition pushforwardWeight
  apply Finset.sum_congr rfl
  intro M _
  simp only [selectedAfterMask, elitistSelect, add_le_add_iff_right]

private theorem linearFitness_signed_xor {n : ℕ} (w : Fin n → ℝ) (x : BitString n) :
    linearFitness w (bitStringXor (fun i => decide (w i < 0)) x) =
      linearFitness (fun i => |w i|) x + (∑ i : Fin n, if w i < 0 then w i else 0) := by
  unfold linearFitness
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : w i < 0
  · cases hxi : x i <;> simp [bitStringXor, hw, hxi, bitValueReal, abs_of_neg hw]
  · have hwi : 0 ≤ w i := le_of_not_gt hw
    cases hxi : x i <;> simp [bitStringXor, hw, hxi, bitValueReal, abs_of_nonneg hwi]

/-- Exact signed-linear fixed-target mean normalization to absolute weights.
Optimization lower bounds additionally require each coefficient to be nonzero. -/
theorem onePlusOne_uniformLinearRuntimeMean_abs {n : ℕ}
    (w : Fin n → ℝ) (p : ℝ) :
    let s : BitString n := fun i => decide (w i < 0)
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (linearFitness w))
        ({bitStringXor s (allOnes n)} : Set (BitString n)) x) =
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (linearFitness (fun i => |w i|)))
        ({allOnes n} : Set (BitString n)) x) := by
  let s : BitString n := fun i => decide (w i < 0)
  let C : ℝ := ∑ i : Fin n, if w i < 0 then w i else 0
  have hf : (fun x => linearFitness w (bitStringXor s x)) =
      (fun x => linearFitness (fun i => |w i|) x + C) := by
    funext x
    exact linearFitness_signed_xor w x
  have hk : onePlusOneTransition p (fun x => linearFitness w (bitStringXor s x)) =
      onePlusOneTransition p (linearFitness (fun i => |w i|)) := by
    rw [hf]
    exact onePlusOneTransition_add_const _ C p
  have h := onePlusOne_uniformRuntimeMean_xor s (linearFitness w) p (bitStringXor s (allOnes n))
  rw [bitStringXor_involutive, hk] at h
  exact h.symm


private def coordinateEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : BitString n ≃ BitString n where
  toFun := fun x i => x (σ i)
  invFun := fun x i => x (σ.symm i)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

private theorem onePlusOneTransition_coordinate {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (fitness : BitString n → ℝ) (p : ℝ) (x y : BitString n) :
    onePlusOneTransition p (fun z => fitness ((coordinateEquiv σ).symm z))
      (coordinateEquiv σ x) (coordinateEquiv σ y) = onePlusOneTransition p fitness x y := by
  classical
  let e := coordinateEquiv σ
  have hmut (x : BitString n) (M : MutationMask n) :
      e (mutateWithMask x M) = mutateWithMask (e x) (σ.symm.finsetCongr M) := by
    funext i
    have hm : i ∈ σ.symm.finsetCongr M ↔ σ i ∈ M := by
      simp
    change (if σ i ∈ M then flipBit (x (σ i)) else x (σ i)) =
      if i ∈ σ.symm.finsetCongr M then flipBit (x (σ i)) else x (σ i)
    simp only [hm]
  have hsel (M : MutationMask n) :
      selectedAfterMask (fun z => fitness (e.symm z)) (e x) (σ.symm.finsetCongr M) =
        e (selectedAfterMask fitness x M) := by
    have hm := (hmut x M).symm
    unfold selectedAfterMask
    rw [hm]
    unfold elitistSelect
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> rfl
  change onePlusOneTransition p (fun z => fitness (e.symm z)) (e x) (e y) = _
  symm
  unfold onePlusOneTransition pushforwardWeight
  refine Fintype.sum_equiv σ.symm.finsetCongr _ _ ?_
  intro M
  rw [hsel]
  have he : e (selectedAfterMask fitness x M) = e y ↔ selectedAfterMask fitness x M = y :=
    e.injective.eq_iff
  simp only [he]
  simp [mutationMaskWeight]

/-- Actual uniform runtime is invariant under a coordinate permutation of weights. -/
theorem onePlusOne_uniformLinearRuntimeMean_permute {n : ℕ}
    (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : ℝ) :
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (linearFitness (fun i => w (σ i))))
        ({allOnes n} : Set (BitString n)) x) =
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (linearFitness w)) ({allOnes n} : Set (BitString n)) x) := by
  classical
  let e := coordinateEquiv σ
  let P := onePlusOneTransition p (linearFitness w)
  let Q := onePlusOneTransition p (fun y => linearFitness w (e.symm y))
  have hf : (fun y => linearFitness w (e.symm y)) = linearFitness (fun i => w (σ i)) := by
    funext y
    unfold linearFitness
    symm
    refine Fintype.sum_equiv σ _ _ ?_
    intro i
    change w (σ i) * bitValueReal (y i) = w (σ i) * bitValueReal (y (σ.symm (σ i)))
    simp
  have heones : e (allOnes n) = allOnes n := by funext i; rfl
  have hkernel : ∀ x y, Q (e x) (e y) = P x y := fun x y =>
    onePlusOneTransition_coordinate σ (linearFitness w) p x y
  have hpoint (x : BitString n) : runtimeSup Q ({allOnes n} : Set (BitString n)) (e x) =
      runtimeSup P ({allOnes n} : Set (BitString n)) x := by
    have hh : runtimeSup Q ({e (allOnes n)} : Set (BitString n)) (e x) =
        runtimeSup P ({allOnes n} : Set (BitString n)) x := by
      unfold runtimeSup
      apply iSup_congr
      intro t
      exact congrArg ENNReal.ofReal (finiteHorizonRuntime_equiv e P Q hkernel (allOnes n) t x)
    simpa only [heones] using hh
  rw [← hf]
  change ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, runtimeSup Q ({allOnes n} : Set (BitString n)) x) =
    ((2 : ENNReal) ^ n)⁻¹ * (∑ x : BitString n, runtimeSup P ({allOnes n} : Set (BitString n)) x)
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  exact (hpoint x).symm


private theorem positiveLinear_max_iff {n : ℕ} (a : Fin n → ℝ)
    (ha : PositiveLinearWeights a) (x : BitString n) :
    (∀ y, linearFitness a y ≤ linearFitness a x) ↔ x = allOnes n := by
  classical
  constructor
  · intro hx
    funext i
    change x i = true
    cases hxi : x i with
    | true => rfl
    | false =>
      exfalso
      have hlt : linearFitness a x < linearFitness a (allOnes n) := by
        unfold linearFitness
        apply Finset.sum_lt_sum
        · intro j _
          cases hxj : x j <;> simp [bitValueReal, allOnes, (ha j).le]
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          simpa [hxi, bitValueReal, allOnes] using ha i
      exact (not_lt_of_ge (hx (allOnes n))) hlt
  · rintro rfl
    exact linearFitness_le_allOnes a (fun i => (ha i).le)

/-- Construct actual affine kernel and optimizer normalization to positive sorted
weights, retaining every selected mutation and accepted tie. -/
theorem onePlusOne_affine_normalization {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (c : ℝ) :
    ∃ (e : BitString n ≃ BitString n) (a : Fin n → ℝ),
      PositiveLinearWeights a ∧ NonincreasingLinearWeights a ∧
      (∀ (p : ℝ) (x y : BitString n),
        onePlusOneTransition p (linearFitness a) (e x) (e y) =
          onePlusOneTransition p (fun z => linearFitness w z + c) x y) ∧
      (∀ x, x ∈ finiteGlobalMaximizers (fun z => linearFitness w z + c) ↔ e x = allOnes n) := by
  classical
  let s : BitString n := fun i => decide (w i < 0)
  let u := bitStringXorEquiv s
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -|w i|)
  let v := coordinateEquiv σ
  let e : BitString n ≃ BitString n := u.trans v
  let a : Fin n → ℝ := fun i => |w (σ i)|
  let C : ℝ := ∑ i : Fin n, if w i < 0 then w i else 0
  let D : ℝ := C + c
  have ha : PositiveLinearWeights a := fun i => abs_pos.mpr (hw (σ i))
  have hm : NonincreasingLinearWeights a := by
    intro i j hij
    have hh := Tuple.monotone_sort (fun i : Fin n => -|w i|) (show i ≤ j from hij)
    change -|w (σ i)| ≤ -|w (σ j)| at hh
    exact neg_le_neg_iff.mp hh
  have hf : (fun y => linearFitness (fun i => |w i|) (v.symm y)) = linearFitness a := by
    funext y
    unfold linearFitness
    symm
    refine Fintype.sum_equiv σ _ _ ?_
    intro i
    change |w (σ i)| * bitValueReal (y i) = |w (σ i)| * bitValueReal (y (σ.symm (σ i)))
    simp
  have hsign : (fun y => linearFitness w (bitStringXor s y)) =
      (fun y => linearFitness (fun i => |w i|) y + C) := by
    funext y
    exact linearFitness_signed_xor w y
  have hk (p : ℝ) (x y : BitString n) :
      onePlusOneTransition p (linearFitness a) (e x) (e y) =
        onePlusOneTransition p (fun z => linearFitness w z + c) x y := by
    have hc := onePlusOneTransition_coordinate σ (linearFitness (fun i => |w i|)) p (u x) (u y)
    rw [hf] at hc
    change onePlusOneTransition p (linearFitness a) (e x) (e y) =
      onePlusOneTransition p (linearFitness (fun i => |w i|)) (u x) (u y) at hc
    have hs := onePlusOneTransition_xor s (linearFitness w) p x y
    rw [hsign, onePlusOneTransition_add_const] at hs
    exact hc.trans (hs.trans (by rw [onePlusOneTransition_add_const]))
  have hscoreInv (y : BitString n) :
      linearFitness w (e.symm y) + c = linearFitness a y + D := by
    change linearFitness w (bitStringXor s (v.symm y)) + c = linearFitness a y + D
    rw [linearFitness_signed_xor]
    change linearFitness (fun i => |w i|) (v.symm y) + C + c = linearFitness a y + D
    rw [congrFun hf y]
    dsimp only [D]
    ring
  have hscore (x : BitString n) : linearFitness w x + c = linearFitness a (e x) + D := by
    have hh := hscoreInv (e x)
    simpa only [Equiv.symm_apply_apply] using hh
  have htarget (x : BitString n) :
      x ∈ finiteGlobalMaximizers (fun z => linearFitness w z + c) ↔ e x = allOnes n := by
    constructor
    · intro hx
      apply (positiveLinear_max_iff a ha (e x)).mp
      intro y
      have hh := hx (e.symm y)
      change linearFitness w (e.symm y) + c ≤ linearFitness w x + c at hh
      rw [hscore (e.symm y), hscore x, Equiv.apply_symm_apply] at hh
      exact (add_le_add_iff_right D).mp hh
    · intro hx
      change ∀ y, linearFitness w y + c ≤ linearFitness w x + c
      intro y
      rw [hscore y, hscore x, hx]
      exact (add_le_add_iff_right D).2 (linearFitness_le_allOnes a (fun i => (ha i).le) (e y))
  exact ⟨e, a, ha, hm, hk, htarget⟩

/-- Actual single-parent elitist search cannot hit a fixed target faster than
minimum-OneMax, at every finite survival horizon. -/
theorem minOneMaxSurvival_le_onePlusOne_target_survival {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (fitness : BitString n → ℝ) (z : BitString n) :
    ∀ t (x : BitString n), minOneMaxSurvival p t (bitStringXor z x) ≤
      finiteLevelSurvival (onePlusOneTransition p fitness) ({z} : Set (BitString n))ᶜ t x := by
  classical
  have hp1 : p ≤ 1 := by linarith
  intro t
  induction t with
  | zero =>
      intro x
      simp [minOneMaxSurvival, finiteLevelSurvival, bitStringXor_count_pos]
  | succ t ih =>
      intro x
      by_cases hx : x = z
      · have hc : bitStringXor z x ∉ {y : BitString n | 0 < oneCount y} := by
          simpa only [Set.mem_setOf_eq, bitStringXor_count_pos] using (show ¬ x ≠ z from not_not.mpr hx)
        have hxout : x ∉ ({z} : Set (BitString n))ᶜ := by simp [hx]
        change finiteLevelSurvival _ _ _ _ ≤ _
        rw [finiteLevelSurvival_eq_zero_of_not_mem _ _ _ _ hc,
          finiteLevelSurvival_eq_zero_of_not_mem _ _ _ _ hxout]
      · have hc : 0 < oneCount (bitStringXor z x) := (bitStringXor_count_pos z x).mpr hx
        have hxlevel : x ∈ ({z} : Set (BitString n))ᶜ := by simpa using hx
        rw [minOneMaxSurvival_succ_mask p t _ hc, finiteLevelSurvival_succ_of_mem _ _ t x hxlevel]
        change (∑ M : MutationMask n, mutationMaskWeight p M * minOneMaxSurvival p t
            (selectedAfterMask (fun y : BitString n => -(oneCount y : ℝ)) (bitStringXor z x) M)) ≤
          ∑ y : BitString n, pushforwardWeight (mutationMaskWeight p) (selectedAfterMask fitness x) y *
            finiteLevelSurvival (onePlusOneTransition p fitness) ({z} : Set (BitString n))ᶜ t y
        rw [pushforwardWeight_expectation]
        apply Finset.sum_le_sum
        intro M _
        apply mul_le_mul_of_nonneg_left _ (mutationMaskWeight_nonneg hp0 hp1 M)
        have hcount : min (oneCount (bitStringXor z x))
            (oneCount (mutateWithMask (bitStringXor z x) M)) ≤
              oneCount (bitStringXor z (selectedAfterMask fitness x M)) := by
          rw [← bitStringXor_mutate z x M]
          unfold selectedAfterMask elitistSelect
          split_ifs
          · exact min_le_right _ _
          · exact min_le_left _ _
        exact (minOneMaxSurvival_count_mono hp0 hpHalf t _ _ (by
          rw [minOneMax_selected_count]
          exact hcount)).trans (ih (selectedAfterMask fitness x M))

private theorem minOneMax_runtimeSup_le_onePlusOne_target_runtimeSup {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (fitness : BitString n → ℝ) (z x : BitString n) :
    runtimeSup (onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ)))
        {allZeros n} (bitStringXor z x) ≤ runtimeSup (onePlusOneTransition p fitness) {z} x := by
  classical
  have hp1 : p ≤ 1 := by linarith
  let P := onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ))
  have hlevel : ({allZeros n} : Set (BitString n))ᶜ = {y | 0 < oneCount y} := by
    ext y
    change y ≠ allZeros n ↔ 0 < oneCount y
    exact (Nat.pos_iff_ne_zero.trans (not_congr (oneCount_zero_iff_point y))).symm
  rw [candidate_runtimeSup_eq_survival_tsum _ _ (onePlusOneTransition_stochastic hp0 hp1 _) _,
    candidate_runtimeSup_eq_survival_tsum _ _ (onePlusOneTransition_stochastic hp0 hp1 _) _]
  apply ENNReal.tsum_le_tsum
  intro t
  apply ENNReal.ofReal_le_ofReal
  have heq : finiteLevelSurvival P ({allZeros n} : Set (BitString n))ᶜ t (bitStringXor z x) =
      finiteLevelSurvival P {y | 0 < oneCount y} t (bitStringXor z x) := by
    congr 1
  rw [heq]
  exact minOneMaxSurvival_le_onePlusOne_target_survival hp0 hpHalf fitness z t x

/-- Actual uniform-start single-parent target runtime dominates minimum-OneMax,
with infinite means and initial optima retained. -/
theorem minOneMax_uniformRuntimeMean_le_onePlusOne_target_uniformRuntimeMean
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (fitness : BitString n → ℝ) (z : BitString n) :
    ((2 : ENNReal)^n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ))) {allZeros n} x) ≤
    ((2 : ENNReal)^n)⁻¹ * (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p fitness) {z} x) := by
  classical
  have hsum : (∑ x : BitString n,
      runtimeSup (onePlusOneTransition p (fun y : BitString n => -(oneCount y : ℝ))) {allZeros n} x) =
      ∑ x : BitString n, runtimeSup (onePlusOneTransition p
        (fun y : BitString n => -(oneCount y : ℝ))) {allZeros n} (bitStringXor z x) := by
    symm
    refine Fintype.sum_equiv (bitStringXorEquiv z) _ _ ?_
    intro x
    rfl
  rw [hsum]
  apply mul_le_mul_right
  exact Finset.sum_le_sum (fun x _ => minOneMax_runtimeSup_le_onePlusOne_target_runtimeSup hp0 hpHalf fitness z x)

end ECRuntime
