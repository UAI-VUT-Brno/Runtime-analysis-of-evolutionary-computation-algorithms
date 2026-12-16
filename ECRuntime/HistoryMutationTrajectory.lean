import ECRuntime.HistoryMutationSurvivalComparison
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Preorder
namespace ECRuntime

/-! P10: the actual history-policy query kernel and its infinite trajectory.
The finite avoidance recursion is identified with measurable cylinders, rather
than assumed to describe the algorithm. The prefix includes all earlier queries. -/

/-- Reindex a natural-time prefix as the repository's finite history. -/
private def mutationHistoryOfIic {n m : ℕ}
    (H : (i : Finset.Iic m) → BitString n) (j : Fin (m + 1)) : BitString n :=
  H ⟨j.val, Finset.mem_Iic.mpr (by omega)⟩

/-- Reindex a finite history as a natural-time prefix. -/
private def mutationHistoryAsIic {n m : ℕ}
    (h : Fin (m + 1) → BitString n) (i : Finset.Iic m) : BitString n :=
  h ⟨i.val, by have hi := Finset.mem_Iic.mp i.property; omega⟩

/-- The two prefix representations preserve every query. -/
private theorem mutationHistory_roundtrip {n m : ℕ} (h : Fin (m + 1) → BitString n) :
    mutationHistoryOfIic (mutationHistoryAsIic h) = h := by
  funext j
  rfl

/-- The already normalized actual offspring row as a probability mass function. -/
private noncomputable def historyMutationQueryPMF {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) : PMF (BitString n) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (historyMutationOffspringWeight π p h y)) (by
    have hr := historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 h
    calc
      (∑ y : BitString n, ENNReal.ofReal (historyMutationOffspringWeight π p h y)) =
          ENNReal.ofReal (∑ y : BitString n, historyMutationOffspringWeight π p h y) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg (fun y _ => hr.1 y)
      _ = 1 := by rw [hr.2]; simp)

/-- The next actual mutation query, conditional on every earlier query. -/
noncomputable def historyMutationQueryKernel {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    Kernel ((i : Finset.Iic m) → BitString n) (BitString n) :=
  Kernel.ofFunOfCountable (fun H =>
    (historyMutationQueryPMF π hp0 hp1 (mutationHistoryOfIic H)).toMeasure)

/-- The actual next-query kernel has total probability one for every history. -/
instance historyMutationQueryKernel_isMarkov {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    IsMarkovKernel (historyMutationQueryKernel π hp0 hp1 m) :=
  ⟨fun H => by
    change IsProbabilityMeasure ((historyMutationQueryPMF π hp0 hp1
      (mutationHistoryOfIic H)).toMeasure)
    infer_instance⟩

/-- Singleton probabilities agree with the actual history mutation row. -/
private theorem historyMutationQueryKernel_singleton {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H : (i : Finset.Iic m) → BitString n) (y : BitString n) :
    historyMutationQueryKernel π hp0 hp1 m H {y} =
      ENNReal.ofReal (historyMutationOffspringWeight π p (mutationHistoryOfIic H) y) := by
  change (historyMutationQueryPMF π hp0 hp1 (mutationHistoryOfIic H)).toMeasure {y} = _
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
  rfl

/-- The genuine infinite query law conditional on an arbitrary supplied prefix. -/
noncomputable def historyMutationTrajectoryMeasure {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) : Measure (ℕ → BitString n) :=
  Kernel.traj (X := fun _ : ℕ => BitString n) (historyMutationQueryKernel π hp0 hp1) m
    (mutationHistoryAsIic h)

/-- The conditional infinite trajectory is a probability measure. -/
instance historyMutationTrajectoryMeasure_isProbability {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) :
    IsProbabilityMeasure (historyMutationTrajectoryMeasure π hp0 hp1 h) := by
  unfold historyMutationTrajectoryMeasure
  infer_instance

/-- Every query in a finite prefix avoids the zero string. -/
def mutationPositivePrefix (n m : ℕ) : Set ((i : Finset.Iic m) → BitString n) :=
  {H | ∀ i, 0 < oneCount (H i)}

/-- The actual avoidance cylinder through query index `N`, including query zero. -/
def historyMutationAvoidanceEvent (n N : ℕ) : Set (ℕ → BitString n) :=
  Preorder.frestrictLe N ⁻¹' mutationPositivePrefix n N

/-- Finite positive-prefix sets are measurable in the finite query space. -/
private theorem measurableSet_mutationPositivePrefix (n m : ℕ) :
    MeasurableSet (mutationPositivePrefix n m) :=
  (mutationPositivePrefix n m).to_countable.measurableSet

/-- Avoidance through a finite query index is a measurable cylinder. -/
theorem measurableSet_historyMutationAvoidanceEvent (n N : ℕ) :
    MeasurableSet (historyMutationAvoidanceEvent n N) :=
  (measurableSet_mutationPositivePrefix n N).preimage (measurable_frestrictLe N)

/-- The recursion's minimum guard detects all queries in the supplied prefix. -/
private theorem mutationHistory_min_positive_iff {n m : ℕ}
    (H : (i : Finset.Iic m) → BitString n) :
    0 < oneCount ((mutationHistoryOfIic H)
      (historyMinimumCountIndex (mutationHistoryOfIic H))) ↔
        H ∈ mutationPositivePrefix n m := by
  constructor
  · intro hg i
    have hi : i.val < m + 1 := by have hh := Finset.mem_Iic.mp i.property; omega
    have hm := historyMinimumCountIndex_minimal (mutationHistoryOfIic H) ⟨i.val, hi⟩
    exact lt_of_lt_of_le hg hm
  · intro hall
    exact hall _

/-- The finite actual avoidance recursion is nonnegative. -/
private theorem historyMutationAvoidance_nonneg {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t {m} (h : Fin (m + 1) → BitString n), 0 ≤ historyMutationAvoidance π p t h := by
  intro t
  induction t with
  | zero => intro m h; dsimp [historyMutationAvoidance]; split_ifs <;> norm_num
  | succ t ih =>
    intro m h
    rw [historyMutationAvoidance]
    split_ifs
    · apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg ((historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 h).1 y)
        (ih (Fin.snoc h y))
    · exact le_rfl

/-- Once a prefix has hit zero, every extension also has zero avoidance. -/
private theorem historyMutationAvoidance_succ_unguarded {n m : ℕ}
    (π : MutationHistoryParentPolicy n) (p : ℝ) (t : ℕ)
    (h : Fin (m + 1) → BitString n) :
    historyMutationAvoidance π p (t + 1) h =
      ∑ y : BitString n, historyMutationOffspringWeight π p h y *
        historyMutationAvoidance π p t (Fin.snoc h y) := by
  classical
  by_cases hg : 0 < oneCount (h (historyMinimumCountIndex h))
  · exact if_pos hg
  · rw [historyMutationAvoidance, if_neg hg]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hnew : ¬0 < oneCount ((Fin.snoc h y : Fin ((m + 1) + 1) → BitString n)
        (historyMinimumCountIndex (Fin.snoc h y))) := by
      have hh := historyMinimumCountIndex_minimal (Fin.snoc h y)
        (historyMinimumCountIndex h).castSucc
      simp only [Fin.snoc_castSucc] at hh
      omega
    have hz : historyMutationAvoidance π p t (Fin.snoc h y) = 0 := by
      cases t <;> simp [historyMutationAvoidance, hnew]
    rw [hz, mul_zero]

/-- Extend a natural-time prefix by the actual next query. -/
private def mutationHistoryExtend {n m : ℕ}
    (H : (i : Finset.Iic m) → BitString n) (y : BitString n) :
    (i : Finset.Iic (m + 1)) → BitString n :=
  _root_.IicProdIoc (X := fun _ : ℕ => BitString n) m (m + 1)
    (H, (MeasurableEquiv.piSingleton (X := fun _ : ℕ => BitString n) m) y)

/-- Natural-time extension is exactly finite-history snoc. -/
private theorem mutationHistoryOfIic_extend {n m : ℕ}
    (H : (i : Finset.Iic m) → BitString n) (y : BitString n) :
    mutationHistoryOfIic (mutationHistoryExtend H y) =
      (Fin.snoc (mutationHistoryOfIic H) y : Fin ((m + 1) + 1) → BitString n) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [mutationHistoryOfIic, mutationHistoryExtend, _root_.IicProdIoc,
      MeasurableEquiv.piSingleton]
  · have hi : i.val ≤ m := by omega
    simp [mutationHistoryOfIic, mutationHistoryExtend, _root_.IicProdIoc, hi]

/-- A one-step prefix integral is integration against the actual next-query row. -/
private theorem mutationPartialTraj_step_lintegral {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H : (i : Finset.Iic m) → BitString n)
    (f : ((i : Finset.Iic (m + 1)) → BitString n) → ENNReal) :
    (∫⁻ H', f H' ∂Kernel.partialTraj (X := fun _ : ℕ => BitString n)
      (historyMutationQueryKernel π hp0 hp1) m (m + 1) H) =
      ∫⁻ y, f (mutationHistoryExtend H y) ∂historyMutationQueryKernel π hp0 hp1 m H := by
  classical
  rw [Kernel.partialTraj_succ_self]
  rw [Kernel.lintegral_map _ (measurable_of_finite _) H (measurable_of_finite _)]
  rw [Kernel.lintegral_id_prod (measurable_of_finite _) _ H]
  rw [Kernel.lintegral_map _ (measurable_of_finite _) H (measurable_of_finite _)]
  rfl

/-- Cylinder probability agrees with the actual finite avoidance recursion. -/
private theorem historyMutationTrajectory_native_avoidance {n : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t m (H : (i : Finset.Iic m) → BitString n),
      Kernel.traj (X := fun _ : ℕ => BitString n) (historyMutationQueryKernel π hp0 hp1) m H
          (historyMutationAvoidanceEvent n (m + t)) =
        ENNReal.ofReal (historyMutationAvoidance π p t (mutationHistoryOfIic H)) := by
  intro t
  induction t with
  | zero =>
    intro m H
    have heq := Kernel.traj_map_frestrictLe_apply
      (X := fun _ : ℕ => BitString n)
      (κ := historyMutationQueryKernel π hp0 hp1) m m H
    have h := congrArg (fun μ => μ (mutationPositivePrefix n m)) heq
    rw [Measure.map_apply (measurable_frestrictLe m) (measurableSet_mutationPositivePrefix n m),
      Kernel.partialTraj_self, Kernel.id_apply] at h
    change Kernel.traj (X := fun _ : ℕ => BitString n)
      (historyMutationQueryKernel π hp0 hp1) m H
        (frestrictLe m ⁻¹' mutationPositivePrefix n m) = _
    rw [h]
    by_cases hg : 0 < oneCount ((mutationHistoryOfIic H)
        (historyMinimumCountIndex (mutationHistoryOfIic H)))
    · have hm := (mutationHistory_min_positive_iff H).1 hg
      simp [historyMutationAvoidance, hg, hm, measurableSet_mutationPositivePrefix]
    · have hm := mt (mutationHistory_min_positive_iff H).2 hg
      simp [historyMutationAvoidance, hg, hm, measurableSet_mutationPositivePrefix]
  | succ t ih =>
    intro m H
    have heq := Kernel.traj_comp_partialTraj
      (X := fun _ : ℕ => BitString n)
      (κ := historyMutationQueryKernel π hp0 hp1) (Nat.le_succ m)
    have h := congrArg (fun K => K H (historyMutationAvoidanceEvent n (m + (t + 1)))) heq
    rw [Kernel.comp_apply' _ _ _ (measurableSet_historyMutationAvoidanceEvent n _)] at h
    rw [← h]
    have hn : m + (t + 1) = (m + 1) + t := by omega
    simp_rw [hn, ih]
    rw [mutationPartialTraj_step_lintegral]
    simp_rw [mutationHistoryOfIic_extend]
    rw [lintegral_fintype]
    simp_rw [historyMutationQueryKernel_singleton]
    rw [historyMutationAvoidance_succ_unguarded]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro y _
      rw [ENNReal.ofReal_mul (by exact
        (historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 _).1 y)]
      exact mul_comm _ _
    · intro y _
      exact mul_nonneg ((historyMutationOffspringWeight_isProbabilityRow π hp0 hp1 _).1 y)
        (historyMutationAvoidance_nonneg π hp0 hp1 _ _)

/-- The history recursion is the actual probability of avoiding zero through
`t` further queries, conditional on any complete supplied query prefix. -/
theorem historyMutationTrajectoryMeasure_avoidance {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℕ) (h : Fin (m + 1) → BitString n) :
    historyMutationTrajectoryMeasure π hp0 hp1 h (historyMutationAvoidanceEvent n (m + t)) =
      ENNReal.ofReal (historyMutationAvoidance π p t h) := by
  simpa only [historyMutationTrajectoryMeasure, mutationHistory_roundtrip] using
    historyMutationTrajectory_native_avoidance π hp0 hp1 t m (mutationHistoryAsIic h)

/-- The actual query trajectory avoids zero at least as long as the minimum
OneMax comparator, for every admissible history parent policy and prefix. -/
theorem minOneMaxSurvival_le_historyMutationTrajectory_avoidance {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hp1 : p ≤ 1) (t : ℕ) (h : Fin (m + 1) → BitString n) :
    ENNReal.ofReal (minOneMaxSurvival p t (h (historyMinimumCountIndex h))) ≤
      historyMutationTrajectoryMeasure π hp0 hp1 h
        (historyMutationAvoidanceEvent n (m + t)) := by
  rw [historyMutationTrajectoryMeasure_avoidance]
  exact ENNReal.ofReal_le_ofReal
    (minOneMaxSurvival_le_historyMutationAvoidance hp0 hpHalf π t h)

/-- Projection within the supplied history is its actual deterministic prefix,
independent of all future parent choices. -/
theorem historyMutationTrajectoryMeasure_map_prefix {n m N : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) (hN : N ≤ m) :
    (historyMutationTrajectoryMeasure π hp0 hp1 h).map (frestrictLe N) =
      Measure.dirac (fun i : Finset.Iic N =>
        h ⟨i.val, Nat.lt_succ_of_le (le_trans (Finset.mem_Iic.mp i.property) hN)⟩) := by
  unfold historyMutationTrajectoryMeasure
  rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_le hN]
  rfl

/-- Reindexing a natural-time prefix to a finite history and back loses no query. -/
private theorem mutationIic_roundtrip {n m : ℕ} (H : (i : Finset.Iic m) → BitString n) :
    mutationHistoryAsIic (mutationHistoryOfIic H) = H := by
  funext i
  rfl

/-- Disintegrate the actual conditional infinite query law over its next
offspring, retaining the full supplied prefix in each continuation. -/
theorem historyMutationTrajectoryMeasure_step {n m : ℕ}
    (π : MutationHistoryParentPolicy n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Fin (m + 1) → BitString n) (s : Set (ℕ → BitString n)) (hs : MeasurableSet s) :
    historyMutationTrajectoryMeasure π hp0 hp1 h s =
      ∑ y : BitString n, ENNReal.ofReal (historyMutationOffspringWeight π p h y) *
        historyMutationTrajectoryMeasure π hp0 hp1 (Fin.snoc h y) s := by
  classical
  have heq := Kernel.traj_comp_partialTraj (X := fun _ : ℕ => BitString n)
    (κ := historyMutationQueryKernel π hp0 hp1) (Nat.le_succ m)
  have hcomp := congrArg (fun K => K (mutationHistoryAsIic h) s) heq
  rw [Kernel.comp_apply' _ _ _ hs] at hcomp
  change Kernel.traj (X := fun _ : ℕ => BitString n) (historyMutationQueryKernel π hp0 hp1)
    m (mutationHistoryAsIic h) s = _
  rw [← hcomp, mutationPartialTraj_step_lintegral, lintegral_fintype]
  apply Finset.sum_congr rfl
  intro y _
  rw [historyMutationQueryKernel_singleton, mutationHistory_roundtrip]
  have hext : mutationHistoryExtend (mutationHistoryAsIic h) y =
      mutationHistoryAsIic (Fin.snoc h y) := by
    simpa only [mutationIic_roundtrip, mutationHistory_roundtrip] using
      congrArg (@mutationHistoryAsIic n (m + 1))
        (mutationHistoryOfIic_extend (mutationHistoryAsIic h) y)
  rw [hext]
  exact mul_comm _ _

end ECRuntime
