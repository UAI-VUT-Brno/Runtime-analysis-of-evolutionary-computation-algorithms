import ECRuntime.IndependentBitFactorialMoment
import ECRuntime.StaticUnaryUnbiasedMutation
import ECRuntime.MultiplicativeDrift
import ECRuntime.FitnessLevel
import ECRuntime.UniformStartZeroCountMean
import ECRuntime.TrajectoryFirstHittingTime
import Mathlib

open scoped BigOperators

namespace ECRuntime

/-- The actual spanning subgraph selected by a Boolean edge genotype.
Endpoint enumeration is supplied explicitly; source simple graphs specialize it
to a bijective enumeration of their edge set. -/
def edgeSubsetGraph {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (x : BitString m) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i, x i = true ∧ s((ends i).1, (ends i).2) = e}

/-- The source graph objective,negated for maximization selection.
A penalty larger than total nonnegative edge weight gives components priority. -/
noncomputable def edgeSubsetFitness {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (x : BitString m) : ℝ :=
  -(penalty*(Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)+
    ∑ i, if x i then w i else 0)

private theorem edgeCost_bounds {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : BitString m) :
    0 ≤ (∑ i, if x i then w i else 0) ∧
      (∑ i, if x i then w i else 0) ≤ ∑ i, w i := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp_all)
  · exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp_all)

private theorem component_card_strict_of_merge {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hGH : G ≤ H) {u v : V}
    (hG : ¬ G.Reachable u v) (hH : H.Reachable u v) :
    Nat.card H.ConnectedComponent < Nat.card G.ConnectedComponent := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let f : G.ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hGH)
  have hs : Function.Surjective f := SimpleGraph.ConnectedComponent.surjective_map_ofLE hGH
  have hn : ¬ Function.Injective f := by
    intro hi
    apply hG
    apply SimpleGraph.ConnectedComponent.exact
    apply hi
    exact SimpleGraph.ConnectedComponent.sound hH
  have hc := Fintype.card_lt_of_surjective_not_injective f hs hn
  simpa only [Nat.card_eq_fintype_card] using hc

private theorem accepted_edgeSubset_components_le {V : Type*} {m : ℕ}
    (ends : Fin m → V × V) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x y : BitString m) (ha : Accepts (edgeSubsetFitness ends w penalty) x y) :
    Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤
      Nat.card (edgeSubsetGraph ends x).ConnectedComponent := by
  have hx := edgeCost_bounds w hw x
  have hy := edgeCost_bounds w hw y
  have hp : 0 < penalty := lt_of_le_of_lt (Finset.sum_nonneg (fun i _ => hw i)) hpenalty
  by_contra hn
  have hc : (Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)+1 ≤
      (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hn)
  have hm := mul_le_mul_of_nonneg_left hc hp.le
  dsimp only [Accepts,edgeSubsetFitness] at ha
  nlinarith only [hx.2,hy.1,hm,hpenalty,ha]

/-- Every actual mask followed by the source scalar elitist selection preserves
nonincrease of the number of components; no mutation law or drift is assumed. -/
theorem edgeSubset_selected_components_le {V : Type*} {m : ℕ}
    (ends : Fin m → V × V) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (mask : MutationMask m) :
    Nat.card (edgeSubsetGraph ends
      (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask)).ConnectedComponent ≤
      Nat.card (edgeSubsetGraph ends x).ConnectedComponent := by
  classical
  unfold selectedAfterMask elitistSelect
  split_ifs with ha
  · exact accepted_edgeSubset_components_le ends w hw penalty hpenalty x _ ha
  · exact le_rfl

/-- Flipping an absent cross-component edge is accepted by the actual source
scalar objective and strictly lowers its actual connected-component count. -/
theorem edgeSubset_selected_singleton_bridge {V : Type*} [Finite V] {m : ℕ}
    (ends : Fin m → V × V) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (i : Fin m) (hi : x i = false)
    (hbridge : ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2) :
    selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
      Nat.card (edgeSubsetGraph ends
        (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).ConnectedComponent <
        Nat.card (edgeSubsetGraph ends x).ConnectedComponent := by
  classical
  let y := mutateWithMask x {i}
  have hle : edgeSubsetGraph ends x ≤ edgeSubsetGraph ends y := by
    intro u v huv
    change (∃ j, x j = true ∧ s((ends j).1, (ends j).2) = s(u,v)) ∧ u ≠ v at huv
    obtain ⟨⟨j,hj,he⟩,huvne⟩ := huv
    change (∃ j, y j = true ∧ s((ends j).1, (ends j).2) = s(u,v)) ∧ u ≠ v
    refine ⟨⟨j,?_,he⟩,huvne⟩
    have hji : j ≠ i := by intro heq; subst j; simp [hi] at hj
    simpa only [y,mutateWithMask_single_other x i j hji] using hj
  have hne : (ends i).1 ≠ (ends i).2 := by
    intro he
    apply hbridge
    simpa only [he] using
      (SimpleGraph.Reachable.refl (G := edgeSubsetGraph ends x) (ends i).2)
  have hadj : (edgeSubsetGraph ends y).Adj (ends i).1 (ends i).2 := by
    change (∃ j, y j = true ∧ s((ends j).1, (ends j).2) = s((ends i).1,(ends i).2)) ∧ _
    refine ⟨⟨i,?_,rfl⟩,hne⟩
    simp [y,hi]
  have hc := component_card_strict_of_merge hle hbridge hadj.reachable
  have hx := edgeCost_bounds w hw x
  have hy := edgeCost_bounds w hw y
  have hp : 0 < penalty := lt_of_le_of_lt (Finset.sum_nonneg (fun j _ => hw j)) hpenalty
  have hcr : (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)+1 ≤
      (Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hc
  have hm := mul_le_mul_of_nonneg_left hcr hp.le
  have ha : Accepts (edgeSubsetFitness ends w penalty) x y := by
    dsimp only [Accepts,edgeSubsetFitness]
    nlinarith only [hx.1,hy.2,hm,hpenalty]
  have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = y :=
    elitistSelect_of_accepts _ x y ha
  exact ⟨hsel,by rw [hsel]; exact hc⟩

private theorem componentQuotient_connected {V : Type*} {G H : SimpleGraph V}
    (hG : G.Connected) : (G.map H.connectedComponentMk).Connected := by
  let Q := G.map H.connectedComponentMk
  have hwalk {u v : V} (p : G.Walk u v) :
      Q.Reachable (H.connectedComponentMk u) (H.connectedComponentMk v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab p ih =>
      have he : Q.Reachable (H.connectedComponentMk a) (H.connectedComponentMk b) := by
        by_cases heq : H.connectedComponentMk a = H.connectedComponentMk b
        · rw [heq]
        · exact (SimpleGraph.map_adj_apply' hab heq).reachable
      exact he.trans ih
  letI : Nonempty V := hG.nonempty
  refine { preconnected := ?_ }
  intro c d
  refine SimpleGraph.ConnectedComponent.ind₂ (fun u v => ?_) c d
  obtain ⟨p⟩ := hG u v
  exact hwalk p

/-- A connected ambient graph supplies at least components minus one DISTINCT
useful mutation coordinates for the actual current edge-subset graph.
No useful-edge count,forest or drift certificate is assumed. -/
theorem edgeSubset_components_le_useful_card_add_one {V : Type*} [Finite V] {m : ℕ}
    (ends : Fin m → V × V) (x : BitString m)
    (hconnected : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤
      Nat.card {i : Fin m // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2}+1 := by
  classical
  let H := edgeSubsetGraph ends x
  let G := edgeSubsetGraph ends (fun _ => true)
  let Q := G.map H.connectedComponentMk
  let I := {i : Fin m // ¬ H.Reachable (ends i).1 (ends i).2}
  have hQ : Q.Connected := componentQuotient_connected hconnected
  have hAdj (i : I) : Q.Adj (H.connectedComponentMk (ends i.val).1)
      (H.connectedComponentMk (ends i.val).2) := by
    have hne : (ends i.val).1 ≠ (ends i.val).2 := by
      intro he
      apply i.property
      simpa only [he] using (SimpleGraph.Reachable.refl (G := H) (ends i.val).2)
    have ha : G.Adj (ends i.val).1 (ends i.val).2 := by
      exact ⟨⟨i.val,rfl,rfl⟩,hne⟩
    exact SimpleGraph.map_adj_apply' ha (fun he => i.property (SimpleGraph.ConnectedComponent.exact he))
  let f : I → Q.edgeSet := fun i =>
    ⟨s(H.connectedComponentMk (ends i.val).1,H.connectedComponentMk (ends i.val).2),hAdj i⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h c d =>
      obtain ⟨hne,u,v,huv,huc,hvd⟩ := (SimpleGraph.map_adj' H.connectedComponentMk G c d).mp he
      change (∃ j, true = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v at huv
      obtain ⟨⟨j,_,hj⟩,_⟩ := huv
      have hmap : s(H.connectedComponentMk (ends j).1,H.connectedComponentMk (ends j).2) = s(c,d) := by
        simpa only [Sym2.map_mk,huc,hvd] using congrArg (Sym2.map H.connectedComponentMk) hj
      have hjuse : ¬ H.Reachable (ends j).1 (ends j).2 := by
        intro hr
        have hd : (s(H.connectedComponentMk (ends j).1,H.connectedComponentMk (ends j).2)).IsDiag :=
          Sym2.mk_isDiag_iff.mpr (SimpleGraph.ConnectedComponent.sound hr)
        rw [hmap] at hd
        exact hne (Sym2.mk_isDiag_iff.mp hd)
      refine ⟨⟨j,hjuse⟩,?_⟩
      apply Subtype.ext
      exact hmap
  have hcards : Nat.card Q.edgeSet ≤ Nat.card I := Nat.card_le_card_of_surjective f hsurj
  exact (hQ.card_vert_le_card_edgeSet_add_one).trans (Nat.add_le_add_right hcards 1)

/-- Actual finite transition-row multiplicative component drift for the source
scalar graph objective. Useful-edge counting and all mask gains are derived;
no drift or projected transition certificate is supplied as a hypothesis. -/
theorem edgeSubset_transition_component_drift {V : Type*} [Finite V] {m : ℕ}
    (ends : Fin m → V × V) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (x : BitString m)
    (hconnected : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C : BitString m → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
    (C x-1)*(law.oneBitMass/(m : ℝ)) ≤
      C x-∑ y, law.transition (edgeSubsetFitness ends w penalty) x y*C y := by
  classical
  dsimp only
  let H := edgeSubsetGraph ends x
  let C : BitString m → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
  let fit := edgeSubsetFitness ends w penalty
  let I := {i : Fin m // ¬ H.Reachable (ends i).1 (ends i).2}
  let q : ℝ := law.oneBitMass/(m : ℝ)
  let gain : MutationMask m → ℝ := fun mask => C x-C (selectedAfterMask fit x mask)
  let f : I → MutationMask m := fun i => {i.val}
  let S : Finset (MutationMask m) := Finset.univ.image f
  have hq : 0 ≤ q := div_nonneg law.oneBitMass_nonneg (Nat.cast_nonneg m)
  have hgain (mask : MutationMask m) : 0 ≤ gain mask := by
    apply sub_nonneg.mpr
    dsimp only [C,fit]
    exact_mod_cast edgeSubset_selected_components_le ends w hw penalty hpenalty x mask
  have hfalse (i : I) : x i.val = false := by
    cases hi : x i.val with
    | false => rfl
    | true =>
      apply False.elim
      apply i.property
      have hne : (ends i.val).1 ≠ (ends i.val).2 := by
        intro he
        apply i.property
        simpa only [he] using (SimpleGraph.Reachable.refl (G := H) (ends i.val).2)
      have ha : H.Adj (ends i.val).1 (ends i.val).2 := ⟨⟨i.val,hi,rfl⟩,hne⟩
      exact ha.reachable
  have hunit (i : I) : 1 ≤ gain (f i) := by
    have hc := (edgeSubset_selected_singleton_bridge ends w hw penalty hpenalty x i.val
      (hfalse i) i.property).2
    have hn := Nat.succ_le_of_lt hc
    have hr : (Nat.card (edgeSubsetGraph ends
        (selectedAfterMask fit x {i.val})).ConnectedComponent : ℝ)+1 ≤ C x := by
      dsimp only [C,fit]
      exact_mod_cast hn
    change 1 ≤ C x-(Nat.card (edgeSubsetGraph ends
      (selectedAfterMask fit x {i.val})).ConnectedComponent : ℝ)
    linarith only [hr]
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact Finset.singleton_injective he
  have hcount : C x-1 ≤ (Nat.card I : ℝ) := by
    have hn := edgeSubset_components_le_useful_card_add_one ends x hconnected
    have hr : C x ≤ (Nat.card I : ℝ)+1 := by
      dsimp only [C,I,H]
      exact_mod_cast hn
    linarith only [hr]
  have hsum : (C x-1)*q ≤ ∑ mask, law.weight mask*gain mask := by
    calc
      (C x-1)*q ≤ (Nat.card I : ℝ)*q := mul_le_mul_of_nonneg_right hcount hq
      _ = ∑ i : I, q := by simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ i : I, law.weight (f i)*gain (f i) := by
        apply Finset.sum_le_sum
        intro i _
        have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i.val.val) i.val.isLt
        have hs : law.weight (f i) = q := law.singletonWeight_eq_oneBitMass_div hm i.val
        rw [← hs]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hunit i) (law.weight_nonneg (f i))
      _ = ∑ mask ∈ S, law.weight mask*gain mask := by
        dsimp only [S]
        rw [Finset.sum_image]
        exact fun i _ j _ he => hinj he
      _ ≤ ∑ mask, law.weight mask*gain mask := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro mask _ _
        exact mul_nonneg (law.weight_nonneg mask) (hgain mask)
  have heq : (∑ mask, law.weight mask*gain mask) =
      C x-∑ y, law.transition fit x y*C y := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit x) C
    change (∑ mask, law.weight mask*(C x-C (selectedAfterMask fit x mask))) =
      C x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*C y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- Actual all-start runtime bound for reaching at most k components.
The target clamp is a proof potential only;mutation and scalar selection are
unchanged. Uniform initialization and the source m-1 numerator are separate. -/
theorem edgeSubset_fixedTarget_runtimeSup_upper {V : Type*} [Finite V] {m : ℕ}
    (ends : Fin m → V × V) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m)
    (hq : 0 < law.oneBitMass/(m : ℝ))
    (hconnected : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : 0 < k) (x : BitString m) :
    runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
      {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} x ≤
      ENNReal.ofReal (if Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ k then 0 else
        (1+Real.log (((Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)-1)/(k : ℝ)))/
          (law.oneBitMass/(m : ℝ))) := by
  classical
  letI : Nonempty V := hconnected.nonempty
  let C : BitString m → ℝ := fun y => (Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)
  let W : BitString m → ℝ := fun y =>
    if Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k then 0 else C y-1
  let q : ℝ := law.oneBitMass/(m : ℝ)
  let P := law.transition (edgeSubsetFitness ends w penalty)
  have hP : IsStochastic P := law.transition_stochastic _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hC (y : BitString m) : (1 : ℝ) ≤ C y := by
    have hn : 1 ≤ Nat.card (edgeSubsetGraph ends y).ConnectedComponent :=
      Nat.succ_le_of_lt Nat.card_pos
    dsimp only [C]
    exact_mod_cast hn
  have hoff (y : BitString m)
      (hy : ¬ Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k) :
      (k : ℝ) ≤ C y-1 := by
    have hn := Nat.succ_le_of_lt (lt_of_not_ge hy)
    have hr : (k : ℝ)+1 ≤ C y := by
      dsimp only [C]
      exact_mod_cast hn
    linarith only [hr]
  have hWnonneg (y : BitString m) : 0 ≤ W y := by
    dsimp only [W]
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr (hC y)
  have hWle (y : BitString m) : W y ≤ C y-1 := by
    dsimp only [W]
    split_ifs
    · exact sub_nonneg.mpr (hC y)
    · exact le_rfl
  have hzero (y : BitString m) : W y = 0 ↔ Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k := by
    by_cases hy : Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k
    · simp only [W,if_pos hy,hy]
    · have hp : 0 < C y-1 := lt_of_lt_of_le hkR (hoff y hy)
      simp only [W,if_neg hy,ne_of_gt hp,hy]
  have htarget : realPotentialTarget W =
      {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} := by
    ext y
    exact hzero y
  have hmin (y : BitString m) (hy : y ∉ realPotentialTarget W) : (k : ℝ) ≤ W y := by
    have hn : ¬ Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k := by
      intro hh
      exact hy ((hzero y).mpr hh)
    simpa only [W,if_neg hn] using hoff y hn
  have hmult : HasMultiplicativeDriftLowerBound P W q := by
    intro y hy
    have hn : ¬ Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k := by
      intro hh
      simp only [W,if_pos hh] at hy
      exact (lt_irrefl 0) hy
    have hWy : W y = C y-1 := if_neg hn
    have hexp := expectedValueAfter_mono P hP W (fun z => C z-1) hWle y
    have hshift : expectedValueAfter P (fun z => C z-1) y = expectedValueAfter P C y-1 := by
      unfold expectedValueAfter
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      simp only [mul_one,hP.2 y]
    rw [hshift] at hexp
    have hd := edgeSubset_transition_component_drift ends w hw penalty hpenalty law y hconnected
    change (C y-1)*q ≤ C y-expectedValueAfter P C y at hd
    change q*W y ≤ W y-expectedValueAfter P W y
    rw [hWy]
    nlinarith only [hd,hexp]
  have hraw := multiplicativeDrift_runtimeSup_le P W q (k : ℝ) hP hq hkR hWnonneg hmin hmult x
  have ht := runtimeSup_congr_target P (realPotentialTarget W)
    {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} htarget x
  rw [ht] at hraw
  have hcert : multiplicativeDriftRuntime q (k : ℝ) W x =
      if Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ k then 0 else
        (1+Real.log ((C x-1)/(k : ℝ)))/q := by
    by_cases hx : Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ k
    · simp [multiplicativeDriftRuntime,additiveDriftRuntime,multiplicativeDriftPotential,W,hx]
    · have hWx : W x ≠ 0 := by
        have hp : 0 < C x-1 := lt_of_lt_of_le hkR (hoff x hx)
        simpa only [W,if_neg hx] using ne_of_gt hp
      rw [multiplicativeDriftRuntime_eq_log_ratio W q (k : ℝ) hkR.ne' x hWx]
      simp only [W,if_neg hx]
      ring
  rw [hcert] at hraw
  exact hraw

private theorem edgeSubset_useful_bit_false {V : Type*} {m : ℕ}
    (ends : Fin m → V × V) (x : BitString m) (i : Fin m)
    (hi : ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2) : x i = false := by
  cases hx : x i with
  | false => rfl
  | true =>
    apply False.elim
    apply hi
    rw [edgeSubsetGraph,SimpleGraph.reachable_fromEdgeSet_eq_reflTransGen_toRel]
    exact Relation.ReflTransGen.single ⟨i,hx,rfl⟩

private theorem edgeSubset_components_le_zeroCount_add_one
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V) (x : BitString m)
    (hc : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ zeroCount x+1 := by
  classical
  let I := {i : Fin m // ¬ (edgeSubsetGraph ends x).Reachable (ends i).1 (ends i).2}
  have hI : Nat.card I ≤ zeroCount x := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← zeroPositions_card]
    apply Finset.card_le_card
    intro i hi
    exact (mem_zeroPositions x i).mpr
      (edgeSubset_useful_bit_false ends x i (Finset.mem_filter.mp hi).2)
  exact (edgeSubset_components_le_useful_card_add_one ends x hc).trans (Nat.add_le_add_right hI 1)

private theorem graph_rare_uniform_scalar {m : ℕ} (hm : 2 ≤ m) :
    1/(2 : ℝ)^m ≤ 1+Real.log (((m : ℝ)-1)/(m : ℝ)) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hMp : (0 : ℝ) < m := by linarith only [hM]
  have hpow : (4 : ℝ) ≤ (2 : ℝ)^m := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    norm_num at hh
    exact hh
  have hinv : 1/(2 : ℝ)^m ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hpow
  have hratio : (1 : ℝ)/2 ≤ ((m : ℝ)-1)/(m : ℝ) := by
    apply (le_div_iff₀ hMp).mpr
    nlinarith only [hM]
  have hlog : -Real.log 2 ≤ Real.log (((m : ℝ)-1)/(m : ℝ)) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) hratio
    simpa only [one_div,Real.log_inv] using hh
  have hlog2 : Real.log 2 < (3 : ℝ)/4 := by linarith [Real.log_two_lt_d9]
  exact hinv.trans (by linarith only [hlog,hlog2])

/-- Qualified source T14 uniform-start component target bound for the actual
mutation/selection kernel. Initialization and the printed m-1 constant are
proved,with explicit edge/target domains and mutation-iteration counting. -/
theorem edgeSubset_uniform_fixedTarget_runtimeMean_upper
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (hq : 0 < law.oneBitMass/(m : ℝ))
    (hconnected : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
    ((2 : ENNReal)^m)⁻¹ * (∑ x : BitString m,
      runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
        {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k} x) ≤
      ENNReal.ofReal ((1+Real.log (((m : ℝ)-1)/(k : ℝ)))/(law.oneBitMass/(m : ℝ))) := by
  classical
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let target : Set (BitString m) := {y | Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ k}
  let q : ℝ := law.oneBitMass/(m : ℝ)
  let D : ℝ := (2 : ℝ)^m
  let A : ℝ := (m : ℝ)-1
  let R : ℝ := (1+Real.log (A/(k : ℝ)))/q
  have hD : 0 < D := by dsimp only [D]; positivity
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hMp : (0 : ℝ) < m := by linarith only [hM]
  have hA : 0 < A := by dsimp only [A]; linarith only [hM]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have haverage (B : BitString m → ℝ) (hB : ∀ x, 0 ≤ B x)
      (hpoint : ∀ x, runtimeSup P target x ≤ ENNReal.ofReal (B x))
      (hmean : (∑ x, B x)/D ≤ R) :
      ((2 : ENNReal)^m)⁻¹*(∑ x, runtimeSup P target x) ≤ ENNReal.ofReal R := by
    have hnormalize : ((2 : ENNReal)^m)⁻¹*ENNReal.ofReal (∑ x, B x) =
        ENNReal.ofReal ((∑ x, B x)/D) := by
      rw [ENNReal.ofReal_div_of_pos hD]
      simp only [D,ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat,div_eq_mul_inv,mul_comm]
    calc
      _ ≤ ((2 : ENNReal)^m)⁻¹*(∑ x, ENNReal.ofReal (B x)) :=
        mul_le_mul_right (Finset.sum_le_sum (fun x _ => hpoint x)) _
      _ = ((2 : ENNReal)^m)⁻¹*ENNReal.ofReal (∑ x, B x) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hB x)]
      _ = ENNReal.ofReal ((∑ x, B x)/D) := hnormalize
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hmean
  change ((2 : ENNReal)^m)⁻¹*(∑ x, runtimeSup P target x) ≤ ENNReal.ofReal R
  by_cases heq : k = m
  · subst k
    let B : BitString m → ℝ := fun x => if x = allZeros m then 1/q else 0
    have hB (x : BitString m) : 0 ≤ B x := by
      dsimp only [B]
      split_ifs
      · exact (div_pos (by norm_num) hq).le
      · exact le_rfl
    have hpoint (x : BitString m) : runtimeSup P target x ≤ ENNReal.ofReal (B x) := by
      have hh := edgeSubset_fixedTarget_runtimeSup_upper ends w hw penalty hpenalty law hq hconnected m hk x
      by_cases hx : Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ m
      · simp only [if_pos hx,ENNReal.ofReal_zero] at hh
        exact hh.trans (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (B x))
      · have hc := edgeSubset_components_le_zeroCount_add_one ends x hconnected
        have hzle := zeroCount_le x
        have hz : zeroCount x = m := by omega
        have hcc : Nat.card (edgeSubsetGraph ends x).ConnectedComponent = m+1 := by omega
        have hfull : zeroPositions x = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simpa only [Finset.card_univ,Fintype.card_fin,zeroPositions_card] using hz.ge
        have hxzero : x = allZeros m := by
          funext i
          change x i = false
          apply (mem_zeroPositions x i).mp
          rw [hfull]
          exact Finset.mem_univ i
        have hb : (if Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ m then (0 : ℝ) else
            (1+Real.log (((Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)-1)/(m : ℝ)))/q) = B x := by
          dsimp only [B]
          rw [if_neg hx,if_pos hxzero,hcc]
          simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,div_self hMp.ne',Real.log_one,add_zero]
        rw [hb] at hh
        exact hh
    apply haverage B hB hpoint
    have hsum : (∑ x, B x) = 1/q := by simp [B]
    change (∑ x, B x)/D ≤ (1+Real.log (((m : ℝ)-1)/(m : ℝ)))/q
    rw [hsum]
    calc
      (1/q)/D = (1/D)/q := by ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hq).mpr (graph_rare_uniform_scalar hm)
  · have hkn : k+1 ≤ m := by omega
    have hkA : (k : ℝ) ≤ A := by
      have hr : (k : ℝ)+1 ≤ m := by exact_mod_cast hkn
      dsimp only [A]
      linarith only [hr]
    let L : ℝ := Real.log (A/(k : ℝ))
    have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hkR).mpr (by simpa only [one_mul] using hkA))
    let B : BitString m → ℝ := fun x => (L+(zeroCount x : ℝ)/A)/q
    have hB (x : BitString m) : 0 ≤ B x :=
      div_nonneg (add_nonneg hL (div_nonneg (Nat.cast_nonneg _) hA.le)) hq.le
    have hpoint (x : BitString m) : runtimeSup P target x ≤ ENNReal.ofReal (B x) := by
      have hh := edgeSubset_fixedTarget_runtimeSup_upper ends w hw penalty hpenalty law hq hconnected k hk x
      apply hh.trans
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : Nat.card (edgeSubsetGraph ends x).ConnectedComponent ≤ k
      · simpa only [if_pos hx] using hB x
      · rw [if_neg hx]
        let v : ℝ := (Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)-1
        have hv : 0 < v := by
          have hn : k+1 ≤ Nat.card (edgeSubsetGraph ends x).ConnectedComponent := by omega
          have hr : (k : ℝ)+1 ≤ (Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ) := by exact_mod_cast hn
          dsimp only [v]
          linarith only [hr,hkR]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hv hA)
        have hident : Real.log (v/(k : ℝ)) = Real.log (v/A)+L := by
          dsimp only [L]
          rw [Real.log_div hv.ne' hkR.ne',Real.log_div hv.ne' hA.ne',Real.log_div hA.ne' hkR.ne']
          ring
        have hlin : 1+Real.log (v/(k : ℝ)) ≤ L+v/A := by
          rw [hident]
          linarith only [hlog]
        have hcount := edgeSubset_components_le_zeroCount_add_one ends x hconnected
        have hrank : v ≤ (zeroCount x : ℝ) := by
          have hr : (Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ) ≤ (zeroCount x : ℝ)+1 := by exact_mod_cast hcount
          dsimp only [v]
          linarith only [hr]
        have hdiv := (div_le_div_iff_of_pos_right hA).mpr hrank
        apply (div_le_div_iff_of_pos_right hq).mpr
        linarith only [hlin,hdiv]
    apply haverage B hB hpoint
    have hnum : (Fintype.card (BitString m) : ℝ) = D := by simp [D]
    have hsum : (∑ x, B x) = (D*L+(∑ x : BitString m, (zeroCount x : ℝ))/A)/q := by
      dsimp only [B]
      rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_div]
      simp only [Finset.card_univ,nsmul_eq_mul,hnum]
    have halg : ((D*L+(∑ x : BitString m, (zeroCount x : ℝ))/A)/q)/D =
        (L+((∑ x : BitString m, (zeroCount x : ℝ))/D)/A)/q := by
      field_simp [hD.ne',hA.ne',hq.ne']
    rw [hsum,halg]
    have hzeroMean : (∑ x : BitString m, (zeroCount x : ℝ))/D = (m : ℝ)/2 :=
      proposed_bitStrings_uniformAverage_zeroCount_eq_half m
    rw [hzeroMean]
    change (L+((m : ℝ)/2)/A)/q ≤ (1+L)/q
    apply (div_le_div_iff_of_pos_right hq).mpr
    have hhalf : (m : ℝ)/2 ≤ A := by dsimp only [A]; linarith only [hM]
    have hh : ((m : ℝ)/2)/A ≤ 1 := (div_le_iff₀ hA).mpr (by simpa only [one_mul] using hhalf)
    linarith only [hh]

/-- Every actual connected cyclic genotype admits a strictly accepted singleton
deletion of a positive-weight selected coordinate,with exact cost decrease.
No tree invariant,edge enumeration injectivity or mutation-law oracle is assumed. -/
theorem edgeSubset_cyclic_exists_accepted_singleton_deletion
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (penalty : ℝ)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    ∃ i : Fin m, x i = true ∧
      selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
      (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).Connected ∧
      (∑ j, if selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} j then w j else 0) =
        (∑ j, if x j then w j else 0)-w i ∧
      edgeSubsetFitness ends w penalty x <
        edgeSubsetFitness ends w penalty (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) := by
  classical
  have hex : ∃ u v, (edgeSubsetGraph ends x).Adj u v ∧
      ¬ (edgeSubsetGraph ends x).IsBridge s(u,v) := by
    by_contra! hn
    exact hcycle (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr (fun _ _ ha => hn _ _ ha))
  obtain ⟨u,v,hadj,hnb⟩ := hex
  change (∃ i, x i = true ∧ s((ends i).1,(ends i).2) = s(u,v)) ∧ u ≠ v at hadj
  obtain ⟨⟨i,hi,he⟩,_⟩ := hadj
  let y := mutateWithMask x {i}
  have hle : (edgeSubsetGraph ends x).deleteEdges {s(u,v)} ≤ edgeSubsetGraph ends y := by
    intro a b hab
    obtain ⟨hab,hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
    change (∃ j, x j = true ∧ s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b at hab
    obtain ⟨⟨j,hj,hej⟩,habne⟩ := hab
    have hji : j ≠ i := by
      intro h
      subst j
      exact hne (by simpa only [Set.mem_singleton_iff] using hej.symm.trans he)
    change (∃ j, y j = true ∧ s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b
    exact ⟨⟨j,by simpa only [y,mutateWithMask_single_other x i j hji] using hj,hej⟩,habne⟩
  have hyconn : (edgeSubsetGraph ends y).Connected :=
    (hconn.connected_delete_edge_of_not_isBridge hnb).mono hle
  have hcard (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have hyi : y i = false := by simp [y,hi]
  have hcost : (∑ j, if y j then w j else 0)+w i = ∑ j, if x j then w j else 0 := by
    have hother : (∑ j ∈ Finset.univ.erase i, if y j then w j else 0) =
        ∑ j ∈ Finset.univ.erase i, if x j then w j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [show y j = x j from mutateWithMask_single_other x i j hji]
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => if y j then w j else 0)
      (Finset.mem_univ i)]
    simp only [hyi,Bool.false_eq_true,if_false,add_zero]
    rw [hother]
    simpa only [hi,if_true] using Finset.sum_erase_add (Finset.univ : Finset (Fin m))
      (fun j => if x j then w j else 0) (Finset.mem_univ i)
  have hfit : edgeSubsetFitness ends w penalty x < edgeSubsetFitness ends w penalty y := by
    dsimp only [edgeSubsetFitness]
    rw [hcard x hconn,hcard y hyconn]
    linarith [hw i]
  have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = y :=
    elitistSelect_of_accepts _ x y hfit.le
  refine ⟨i,hi,hsel,?_,?_,?_⟩
  · rw [hsel]
    exact hyconn
  · rw [hsel]
    linarith only [hcost]
  · rw [hsel]
    exact hfit

/-- An actual connected genotype contains a graph-tree genotype whose extra
selected coordinates have accepted connected singleton deletions. Their actual
selected cost gains sum exactly to the coordinate surplus over that genotype.
No indexed-basis cardinality or optimum exchange certificate is assumed. -/
theorem edgeSubset_exists_tree_with_extra_deletion_surplus
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (penalty : ℝ)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected) :
    let C := fun z : BitString m => ∑ j, if z j then w j else 0
    ∃ t : BitString m, (∀ i, t i = true → x i = true) ∧
      (edgeSubsetGraph ends t).IsTree ∧
      (∀ i, x i = true → t i = false →
        selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
        (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).Connected ∧
        C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) = C x-w i) ∧
      (∑ i ∈ (Finset.univ.filter (fun j : Fin m => x j = true ∧ t j = false)),
        (C x-C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}))) = C x-C t := by
  classical
  dsimp only
  let C := fun z : BitString m => ∑ j, if z j then w j else 0
  obtain ⟨T,hTx,hT⟩ := hconn.exists_isTree_le
  let t : BitString m := fun i => decide (x i = true ∧ T.Adj (ends i).1 (ends i).2)
  have hti (i : Fin m) : t i = true ↔ x i = true ∧ T.Adj (ends i).1 (ends i).2 := by simp [t]
  have hsub (i : Fin m) (hi : t i = true) : x i = true := ((hti i).mp hi).1
  have hgraph : edgeSubsetGraph ends t = T := by
    ext u v
    constructor
    · intro ha
      change (∃ j, t j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v at ha
      obtain ⟨⟨j,hj,he⟩,_⟩ := ha
      have hm : s((ends j).1,(ends j).2) ∈ T.edgeSet := ((hti j).mp hj).2
      rw [he] at hm
      exact hm
    · intro ha
      have hg := hTx ha
      change (∃ j, x j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v at hg
      obtain ⟨⟨j,hj,he⟩,hne⟩ := hg
      change (∃ j, t j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v
      refine ⟨⟨j,(hti j).mpr ⟨hj,?_⟩,he⟩,hne⟩
      change s((ends j).1,(ends j).2) ∈ T.edgeSet
      rw [he]
      exact ha
  have htTree : (edgeSubsetGraph ends t).IsTree := by rw [hgraph]; exact hT
  have hcard (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have hdelete (i : Fin m) (hxi : x i = true) (hti0 : t i = false) :
      selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = mutateWithMask x {i} ∧
      (edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i})).Connected ∧
      C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) = C x-w i := by
    let y := mutateWithMask x {i}
    have hle : edgeSubsetGraph ends t ≤ edgeSubsetGraph ends y := by
      intro a b ha
      change (∃ j, t j = true ∧ s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b at ha
      obtain ⟨⟨j,hj,he⟩,hne⟩ := ha
      have hji : j ≠ i := by intro h; subst j; simp [hti0] at hj
      change (∃ j, y j = true ∧ s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b
      exact ⟨⟨j,by simpa only [y,mutateWithMask_single_other x i j hji] using hsub j hj,he⟩,hne⟩
    have hyconn : (edgeSubsetGraph ends y).Connected := htTree.connected.mono hle
    have hcost : C y = C x-w i := by
      calc
        C y = ∑ j, ((if x j then w j else 0)-(if j = i then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j; simp [y,hxi]
          · simp [y,mutateWithMask_single_other x i j hji,hji]
        _ = C x-w i := by rw [Finset.sum_sub_distrib]; simp [C]
    have hfit : edgeSubsetFitness ends w penalty x < edgeSubsetFitness ends w penalty y := by
      dsimp only [edgeSubsetFitness]
      rw [hcard x hconn,hcard y hyconn]
      simp only [Nat.cast_one]
      change -(penalty*1+C x) < -(penalty*1+C y)
      linarith [hw i]
    have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i} = y :=
      elitistSelect_of_accepts _ x y hfit.le
    exact ⟨hsel,by rw [hsel]; exact hyconn,by rw [hsel]; exact hcost⟩
  refine ⟨t,hsub,htTree,hdelete,?_⟩
  calc
    _ = ∑ i ∈ (Finset.univ.filter (fun j : Fin m => x j = true ∧ t j = false)), w i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hxi,hti0⟩ := (Finset.mem_filter.mp hi).2
      change C x-C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i}) = w i
      rw [(hdelete i hxi hti0).2.2]
      ring
    _ = ∑ i, if x i = true ∧ t i = false then w i else 0 := Finset.sum_filter _ _
    _ = ∑ i, ((if x i then w i else 0)-(if t i then w i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ht : t i = true
      · simp [ht,hsub i ht]
      · have ht0 : t i = false := Bool.eq_false_iff.mpr ht
        cases x i <;> simp [ht0]
    _ = C x-C t := by exact Finset.sum_sub_distrib _ _

private theorem tree_exists_exchange_edge {V : Type*} [Fintype V]
    (T O : SimpleGraph V) (hT : T.IsTree) (hO : O.Connected)
    (e : Sym2 V) (heT : e ∈ T.edgeSet) (heO : e ∉ O.edgeSet) :
    ∃ f : Sym2 V, f ∈ O.edgeSet ∧ f ∉ T.edgeSet ∧
      ((T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree := by
  classical
  let A := T.deleteEdges {e}
  let U := A ⊔ O
  have hAT : A ≤ T := T.deleteEdges_le {e}
  have hU : U.Connected := hO.mono le_sup_right
  obtain ⟨R,hAR,hRU,hR⟩ := hU.exists_isTree_le_of_le_of_isAcyclic
    (show A ≤ U from le_sup_left) (hT.isAcyclic.anti hAT)
  have hAE : A.edgeFinset = T.edgeFinset.erase e := by
    ext g
    simp [A,SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_deleteEdges,and_comm]
  have heTf : e ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heT
  have hAc : A.edgeFinset.card+1 = T.edgeFinset.card := by
    rw [hAE]; exact Finset.card_erase_add_one heTf
  have hRc := hR.card_edgeFinset
  have hTc := hT.card_edgeFinset
  have hsub : A.edgeFinset ⊆ R.edgeFinset := SimpleGraph.edgeFinset_mono hAR
  have hdiff : (R.edgeFinset \ A.edgeFinset).card = 1 := by
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hdiff
  have hfd : f ∈ R.edgeFinset \ A.edgeFinset := by rw [hf]; simp
  obtain ⟨hfR,hfA⟩ := Finset.mem_sdiff.mp hfd
  have hfRe : f ∈ R.edgeSet := SimpleGraph.mem_edgeFinset.mp hfR
  have hfAe : f ∉ A.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using hfA
  have hfO : f ∈ O.edgeSet := by
    have h := SimpleGraph.edgeSet_mono hRU hfRe
    change f ∈ (A ⊔ O).edgeSet at h
    rw [SimpleGraph.edgeSet_sup] at h
    exact h.resolve_left hfAe
  have hfe : f ≠ e := by intro h; exact heO (h ▸ hfO)
  have hfT : f ∉ T.edgeSet := by
    intro h
    apply hfAe
    change f ∈ (T.deleteEdges {e}).edgeSet
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨h,by simpa using hfe⟩
  have hfin : R.edgeFinset = A.edgeFinset ∪ {f} := by
    rw [← hf]; exact (Finset.union_sdiff_of_subset hsub).symm
  have hset : R.edgeSet = A.edgeSet ∪ {f} := by
    ext g
    have h := congrArg (fun s : Finset (Sym2 V) => g ∈ s) hfin
    simpa using h
  have hReq : R = A ⊔ SimpleGraph.fromEdgeSet {f} := by
    calc
      R = SimpleGraph.fromEdgeSet R.edgeSet := R.fromEdgeSet_edgeSet.symm
      _ = SimpleGraph.fromEdgeSet (A.edgeSet ∪ {f}) := by rw [hset]
      _ = A ⊔ SimpleGraph.fromEdgeSet {f} := by
        rw [SimpleGraph.fromEdgeSet_union,A.fromEdgeSet_edgeSet]
  exact ⟨f,hfO,hfT,by rw [← hReq]; exact hR⟩

/-- Every tree coordinate absent from a connected comparison genotype admits
an actual tree-preserving pair mutation. Unordered distinct nonloop labels are
explicit;per-edge existence supplies neither matching nor weight acceptance. -/
theorem edgeSubset_tree_exists_pair_exchange
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t o : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (ho : (edgeSubsetGraph ends o).Connected)
    (i : Fin m) (hti : t i = true) (hoi : o i = false) :
    ∃ j : Fin m, o j = true ∧ t j = false ∧ j ≠ i ∧
      (edgeSubsetGraph ends (mutateWithMask t {i,j})).IsTree := by
  classical
  let E := fun k : Fin m => s((ends k).1,(ends k).2)
  have hmem (z : BitString m) (e : Sym2 V) :
      e ∈ (edgeSubsetGraph ends z).edgeSet ↔ ∃ k, z k = true ∧ E k = e := by
    rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · exact fun h => h.1
    · rintro ⟨k,hk,rfl⟩
      refine ⟨⟨k,hk,rfl⟩,?_⟩
      simpa only [E,Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop k
  have hei : E i ∈ (edgeSubsetGraph ends t).edgeSet := (hmem t (E i)).mpr ⟨i,hti,rfl⟩
  have heo : E i ∉ (edgeSubsetGraph ends o).edgeSet := by
    intro h
    obtain ⟨k,hk,he⟩ := (hmem o (E i)).mp h
    have hki : k = i := hends he
    subst k
    simp [hoi] at hk
  obtain ⟨f,hfo,hft,hftree⟩ := tree_exists_exchange_edge
    (edgeSubsetGraph ends t) (edgeSubsetGraph ends o) ht ho (E i) hei heo
  obtain ⟨j,hoj,hej⟩ := (hmem o f).mp hfo
  have htj : t j = false := by
    cases h : t j
    · rfl
    · exact False.elim (hft ((hmem t f).mpr ⟨j,h,hej⟩))
  have hji : j ≠ i := by intro h; subst j; simp [hti] at htj
  have hflipi : mutateWithMask t {i,j} i = false := by simp [mutateWithMask,hti]
  have hflipj : mutateWithMask t {i,j} j = true := by simp [mutateWithMask,htj]
  have hother (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
      mutateWithMask t {i,j} k = t k := by simp [mutateWithMask,hki,hkj]
  have hset : (edgeSubsetGraph ends (mutateWithMask t {i,j})).edgeSet =
      ((edgeSubsetGraph ends t).edgeSet \ {E i}) ∪ {f} := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,hk,hek⟩ := (hmem _ g).mp hg
      by_cases hki : k = i
      · subst k; rw [hflipi] at hk; contradiction
      by_cases hkj : k = j
      · subst k
        exact Or.inr (show g = f from hek.symm.trans hej)
      · apply Or.inl
        refine ⟨(hmem t g).mpr ⟨k,by rw [hother k hki hkj] at hk; exact hk,hek⟩,?_⟩
        intro he
        have hEq : E k = E i := hek.trans (Set.mem_singleton_iff.mp he)
        exact hki (hends hEq)
    · intro hg
      rcases hg with ⟨hgt,hgi⟩ | hgf
      · obtain ⟨k,hk,hek⟩ := (hmem t g).mp hgt
        have hki : k ≠ i := by intro h; subst k; exact hgi (by simpa using hek.symm)
        have hkj : k ≠ j := by intro h; subst k; simp [htj] at hk
        exact (hmem _ g).mpr ⟨k,by rw [hother k hki hkj]; exact hk,hek⟩
      · exact (hmem _ g).mpr ⟨j,hflipj,hej.trans (Set.mem_singleton_iff.mp hgf).symm⟩
  have hnd : f ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet] using (edgeSubsetGraph ends o).not_isDiag_of_mem_edgeSet hfo
  have hfs : ({f} : Set (Sym2 V)) \ Sym2.diagSet = {f} := by
    ext g
    constructor
    · exact fun h => h.1
    · intro hg
      refine ⟨hg,?_⟩
      have heq : g = f := Set.mem_singleton_iff.mp hg
      simpa only [heq] using hnd
  have hgraph : edgeSubsetGraph ends (mutateWithMask t {i,j}) =
      ((edgeSubsetGraph ends t).deleteEdges {E i}) ⊔ SimpleGraph.fromEdgeSet {f} := by
    apply SimpleGraph.edgeSet_injective
    rw [hset,SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_fromEdgeSet,hfs]
  exact ⟨j,hoj,htj,hji,by rw [hgraph]; exact hftree⟩

/-- Actual scalar elitist selection preserves connectedness and nonincrease
of coordinate weight from a connected parent for every mask. This includes
cyclic offspring and assumes no tree,progress,mutation-law or drift certificate. -/
theorem edgeSubset_selected_connected_cost_le
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected)
    (mask : MutationMask m) :
    (edgeSubsetGraph ends
      (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask)).Connected ∧
      (∑ i, if selectedAfterMask (edgeSubsetFitness ends w penalty) x mask i then w i else 0) ≤
        ∑ i, if x i then w i else 0 := by
  classical
  let y := selectedAfterMask (edgeSubsetFitness ends w penalty) x mask
  letI : Nonempty V := hconn.nonempty
  have hcx : Nat.card (edgeSubsetGraph ends x).ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hconn.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have hle : Nat.card (edgeSubsetGraph ends y).ConnectedComponent ≤ 1 := by
    have h := edgeSubset_selected_components_le ends w hw penalty hpenalty x mask
    rw [hcx] at h
    exact h
  have hpos : 0 < Nat.card (edgeSubsetGraph ends y).ConnectedComponent := Nat.card_pos
  have hcy : Nat.card (edgeSubsetGraph ends y).ConnectedComponent = 1 := by omega
  have hsub : Subsingleton (edgeSubsetGraph ends y).ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.mp hcy).1
  have hyconn : (edgeSubsetGraph ends y).Connected :=
    ⟨fun u v => SimpleGraph.ConnectedComponent.exact
      (hsub.elim ((edgeSubsetGraph ends y).connectedComponentMk u)
        ((edgeSubsetGraph ends y).connectedComponentMk v))⟩
  have hfit : edgeSubsetFitness ends w penalty x ≤ edgeSubsetFitness ends w penalty y := by
    dsimp only [y,selectedAfterMask,elitistSelect]
    split_ifs with h
    · exact h
    · exact le_rfl
  refine ⟨hyconn,?_⟩
  dsimp only [edgeSubsetFitness] at hfit
  rw [hcx,hcy] at hfit
  linarith only [hfit]

namespace StaticUnaryUnbiasedMutation

/-- Actual pair-only 2-opt RLS:flip one uniformly chosen unordered coordinate pair. -/
noncomputable def uniformTwoBitLaw {m : ℕ} (hm : 2 ≤ m) :
    StaticUnaryUnbiasedMutation m := by
  classical
  have hC : 0 < (m.choose 2 : ℝ) := by exact_mod_cast (Nat.choose_pos hm)
  refine
    { weight := fun M => if M.card = 2 then (m.choose 2 : ℝ)⁻¹ else 0
      weight_nonneg := ?_
      weight_sum := ?_
      card_invariant := ?_ }
  · intro M
    split_ifs
    · exact inv_nonneg.mpr hC.le
    · exact le_rfl
  · have hmembership (M : MutationMask m) :
        (M.card = 2) ↔ M ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) := by simp
    have hsum :
        (∑ M : MutationMask m, if M.card = 2 then (m.choose 2 : ℝ)⁻¹ else 0) =
          ∑ M ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
            (m.choose 2 : ℝ)⁻¹ := by
      simp_rw [hmembership]
      exact Finset.sum_ite_mem_eq
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin m)))
        (fun _M : MutationMask m => (m.choose 2 : ℝ)⁻¹)
    calc
      _ = ∑ M ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
          (m.choose 2 : ℝ)⁻¹ := hsum
      _ = (m.choose 2 : ℝ)*(m.choose 2 : ℝ)⁻¹ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        simp only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      _ = 1 := mul_inv_cancel₀ hC.ne'
  · intro A B hcard
    simp only [hcard]

/-- Exact source specified-pair mass,with zero weight on every other radius. -/
theorem uniformTwoBitLaw_weight {m : ℕ} (hm : 2 ≤ m) (M : MutationMask m) :
    (uniformTwoBitLaw hm).weight M =
      if M.card = 2 then 2/((m : ℝ)*((m : ℝ)-1)) else 0 := by
  classical
  change (if M.card = 2 then (m.choose 2 : ℝ)⁻¹ else 0) = _
  rw [Nat.cast_choose_two,inv_div]

end StaticUnaryUnbiasedMutation

private theorem edgeSubset_edge_card_eq_oneCount
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2) (x : BitString m) :
    Nat.card (edgeSubsetGraph ends x).edgeSet = oneCount x := by
  classical
  let S := {i : Fin m // x i = true}
  let G := edgeSubsetGraph ends x
  let f : S → G.edgeSet := fun i => ⟨s((ends i.val).1,(ends i.val).2),by
    change s((ends i.val).1,(ends i.val).2) ∈ (edgeSubsetGraph ends x).edgeSet
    rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨⟨i.val,i.property,rfl⟩,?_⟩
    simpa only [Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop i.val⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply hends
    exact congrArg Subtype.val h
  have hs : Function.Surjective f := by
    rintro ⟨e,he⟩
    change e ∈ (edgeSubsetGraph ends x).edgeSet at he
    rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i,hix,hei⟩ := he.1
    refine ⟨⟨i,hix⟩,?_⟩
    apply Subtype.ext
    exact hei
  calc
    _ = Nat.card S := (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm
    _ = oneCount x := by
      simp [S,Nat.card_eq_fintype_card,Fintype.card_subtype,oneCount,bitValue]

private theorem pair_toggle_oneCount_balance {m : ℕ} (x : BitString m)
    (i j : Fin m) (hij : i ≠ j) :
    oneCount (mutateWithMask x {i,j})+bitValue (x i)+bitValue (x j) =
      oneCount x+bitValue (!(x i))+bitValue (!(x j)) := by
  classical
  let y := mutateWithMask x {i,j}
  have hp (k : Fin m) :
      bitValue (y k)+(if k = i then bitValue (x i) else 0)+
          (if k = j then bitValue (x j) else 0) =
        bitValue (x k)+(if k = i then bitValue (!(x i)) else 0)+
          (if k = j then bitValue (!(x j)) else 0) := by
    by_cases hki : k = i
    · subst k
      simp [y,mutateWithMask,hij,flipBit,add_comm]
    · by_cases hkj : k = j
      · subst k
        simp [y,mutateWithMask,hij.symm,flipBit,add_comm]
      · simp [y,mutateWithMask,hki,hkj]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun k _ => hp k)
  simpa [oneCount,Finset.sum_add_distrib] using h

/-- Actual scalar selection preserves a tree under empty or two-coordinate
mutation masks,with positive weights and source-valid simple-edge coordinates.
This is a pointwise invariant,not a trajectory,clock,drift or runtime premise. -/
theorem edgeSubset_selected_tree_of_zero_or_pair
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (mask : MutationMask m) (hmask : mask.card = 0 ∨ mask.card = 2) :
    (edgeSubsetGraph ends
      (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask)).IsTree := by
  classical
  rcases hmask with hzero | htwo
  · have hm : mask = ∅ := Finset.card_eq_zero.mp hzero
    subst mask
    simpa [selectedAfterMask,elitistSelect] using hx
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp htwo
    let y := mutateWithMask x {i,j}
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    by_cases ha : Accepts (edgeSubsetFitness ends w penalty) x y
    · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j} = y :=
        elitistSelect_of_accepts _ x y ha
      have hd := edgeSubset_selected_connected_cost_le ends w (fun k => (hw k).le)
        penalty hpenalty x hx.connected {i,j}
      rw [hsel] at hd
      have hyconn := hd.1
      have hcostle : C y ≤ C x := hd.2
      have hxcount : oneCount x+1 = Nat.card V := by
        have h := (SimpleGraph.isTree_iff_connected_and_card.mp hx).2
        rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop x] at h
        exact h
      have hycount : Nat.card V ≤ oneCount y+1 := by
        have h := hyconn.card_vert_le_card_edgeSet_add_one
        rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop y] at h
        exact h
      have hbal : oneCount y+bitValue (x i)+bitValue (x j) =
          oneCount x+bitValue (!(x i))+bitValue (!(x j)) :=
        pair_toggle_oneCount_balance x i j hij
      have hxy : oneCount y = oneCount x := by
        by_cases hb : x i = false ∧ x j = false
        · have hp (k : Fin m) :
              (if y k then w k else 0) = (if x k then w k else 0)+
                (if k = i then w i else 0)+(if k = j then w j else 0) := by
            by_cases hki : k = i
            · subst k
              simp [y,mutateWithMask,hb.1,hij]
            · by_cases hkj : k = j
              · subst k
                simp [y,mutateWithMask,hb.2,hij.symm]
              · simp [y,mutateWithMask,hki,hkj]
          have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun k _ => hp k)
          have hcost : C y = C x+w i+w j := by
            simpa [C,Finset.sum_add_distrib] using hsum
          exfalso
          linarith only [hcostle,hcost,hw i,hw j]
        · cases hi : x i <;> cases hj : x j
          · exact False.elim (hb ⟨hi,hj⟩)
          all_goals
            simp [hi,hj] at hbal
            omega
      rw [hsel]
      apply SimpleGraph.isTree_iff_connected_and_card.mpr
      refine ⟨hyconn,?_⟩
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop y,hxy]
      exact hxcount
    · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j} = x :=
        elitistSelect_of_rejects _ x y ha
      rw [hsel]
      exact hx

/-- The actual finite connected-genotype space has an intrinsic minimum
represented by a tree. Positive-weight cycle deletion proves acyclicity;
no supplied optimum,unit gap,mutation or runtime certificate is assumed. -/
theorem edgeSubset_exists_minimum_connected_tree
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      ∀ x : BitString m, (edgeSubsetGraph ends x).Connected →
        (∑ i, if o i then w i else 0) ≤ ∑ i, if x i then w i else 0 := by
  classical
  let C : BitString m → ℝ := fun x => ∑ i, if x i then w i else 0
  let S : Finset (BitString m) := Finset.univ.filter
    (fun x => (edgeSubsetGraph ends x).Connected)
  have hS : S.Nonempty :=
    ⟨fun _ => true,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hambient⟩⟩
  obtain ⟨o,ho,hmin⟩ := Finset.exists_min_image S C hS
  have hoc : (edgeSubsetGraph ends o).Connected := (Finset.mem_filter.mp ho).2
  have hoa : (edgeSubsetGraph ends o).IsAcyclic := by
    by_contra hcycle
    obtain ⟨i,_,_,hy,hcost,_⟩ :=
      edgeSubset_cyclic_exists_accepted_singleton_deletion ends w hw 0 o hoc hcycle
    have hmem : selectedAfterMask (edgeSubsetFitness ends w 0) o {i} ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
    have hle := hmin _ hmem
    change C _ = C o-w i at hcost
    linarith only [hle,hcost,hw i]
  refine ⟨o,⟨hoc,hoa⟩,?_⟩
  intro x hx
  exact hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)

open scoped Classical

private theorem edgeSubset_twoBit_transition_non_tree
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (x y : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (hy : ¬ (edgeSubsetGraph ends y).IsTree) :
    (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty) x y = 0 := by
  classical
  unfold StaticUnaryUnbiasedMutation.transition finiteRandomTransition pushforwardWeight
  apply Finset.sum_eq_zero
  intro M _
  by_cases hM : M.card = 2
  · have ht := edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop
      w hw penalty hpenalty x hx M (Or.inr hM)
    have hne : selectedAfterMask (edgeSubsetFitness ends w penalty) x M ≠ y := by
      intro he
      rw [he] at ht
      exact hy ht
    simp [hne]
  · simp [StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight,hM]

/-- From a tree start, the actual two-bit RLS Bellman clock to a scalar
cost threshold equals the clock to the literal tree-and-cost target. -/
theorem edgeSubset_twoBit_finiteHorizon_tree_target_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (L : ℝ)
    (t : ℕ) (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    finiteHorizonRuntime ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (∑ i, if z i then w i else 0) ≤ L} t x =
    finiteHorizonRuntime ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i then w i else 0) ≤ L} t x := by
  classical
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases hcost : (∑ i, if x i then w i else 0) ≤ L
    · simp [finiteHorizonRuntime,hcost,hx]
    · simp only [finiteHorizonRuntime,Set.mem_setOf_eq,hcost,and_false,if_false]
      congr 1
      unfold expectedValueAfter
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : (edgeSubsetGraph ends y).IsTree
      · rw [ih y hy]
      · rw [edgeSubset_twoBit_transition_non_tree ends hends hnoloop
          w hw penalty hpenalty hm x y hx hy]
        simp

/-- The actual RLS unrestricted selected-state clocks agree from tree starts;
this is an ENNReal equality, including infinite hitting times. -/
theorem edgeSubset_twoBit_runtimeSup_tree_target_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (L : ℝ)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    runtimeSup ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (∑ i, if z i then w i else 0) ≤ L} x =
    runtimeSup ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧ (∑ i, if z i then w i else 0) ≤ L} x := by
  classical
  unfold runtimeSup
  congr 1
  funext t
  rw [edgeSubset_twoBit_finiteHorizon_tree_target_eq ends hends hnoloop
    w hw penalty hpenalty hm L t x hx]

private theorem tree_exists_exchange_of_fixed_added_edge
    {V : Type*} [Fintype V]
    (T H : SimpleGraph V) (hT : T.IsTree) (hHT : H ≤ T)
    (f : Sym2 V) (hfT : f ∉ T.edgeSet) (hfdiag : ¬ f.IsDiag)
    (hHf : (H ⊔ SimpleGraph.fromEdgeSet {f}).IsAcyclic) :
    ∃ e : Sym2 V, e ∈ T.edgeSet ∧ e ∉ H.edgeSet ∧
      ((T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree := by
  classical
  let A := H ⊔ SimpleGraph.fromEdgeSet {f}
  let U := T ⊔ SimpleGraph.fromEdgeSet {f}
  have hAU : A ≤ U := sup_le_sup hHT le_rfl
  have hU : U.Connected := hT.connected.mono le_sup_left
  obtain ⟨S,hAS,hSU,hS⟩ :=
    hU.exists_isTree_le_of_le_of_isAcyclic hAU hHf
  have hHS : H ≤ S := le_trans le_sup_left hAS
  have hfedge : f ∈ (SimpleGraph.fromEdgeSet {f}).edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨by simp,?_⟩
    simpa only [Sym2.mem_diagSet] using hfdiag
  have hfS : f ∈ S.edgeSet :=
    SimpleGraph.edgeSet_mono (le_trans le_sup_right hAS) hfedge
  have hSdiff : S.edgeFinset \ T.edgeFinset = {f} := by
    ext g
    constructor
    · intro hg
      obtain ⟨hgS,hgT⟩ := Finset.mem_sdiff.mp hg
      have hgSe : g ∈ S.edgeSet := SimpleGraph.mem_edgeFinset.mp hgS
      have hgTe : g ∉ T.edgeSet := by
        simpa only [SimpleGraph.mem_edgeFinset] using hgT
      have hgU := SimpleGraph.edgeSet_mono hSU hgSe
      change g ∈ (T ⊔ SimpleGraph.fromEdgeSet {f}).edgeSet at hgU
      rw [SimpleGraph.edgeSet_sup] at hgU
      have hgF := hgU.resolve_left hgTe
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hgF
      simpa only [Finset.mem_singleton,Set.mem_singleton_iff] using hgF.1
    · intro hg
      have hgf : g = f := Finset.mem_singleton.mp hg
      subst g
      exact Finset.mem_sdiff.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hfS,
          by simpa only [SimpleGraph.mem_edgeFinset] using hfT⟩
  have hSc := hS.card_edgeFinset
  have hTc := hT.card_edgeFinset
  have hcard : T.edgeFinset.card = S.edgeFinset.card := by omega
  have hTdiffCard : (T.edgeFinset \ S.edgeFinset).card = 1 := by
    have hc : (T.edgeFinset \ S.edgeFinset).card =
        (S.edgeFinset \ T.edgeFinset).card :=
      Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
    rw [hSdiff] at hc
    simpa only [Finset.card_singleton] using hc
  obtain ⟨e,hTdiff⟩ := Finset.card_eq_one.mp hTdiffCard
  have heD : e ∈ T.edgeFinset \ S.edgeFinset := by rw [hTdiff]; simp
  obtain ⟨heTf,heSf⟩ := Finset.mem_sdiff.mp heD
  have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp heTf
  have heS : e ∉ S.edgeSet := by
    simpa only [SimpleGraph.mem_edgeFinset] using heSf
  have heH : e ∉ H.edgeSet := by
    intro he
    exact heS (SimpleGraph.edgeSet_mono hHS he)
  have hSdiffSet : S.edgeSet \ T.edgeSet = {f} := by
    ext g
    have hh : g ∈ S.edgeFinset \ T.edgeFinset ↔
        g ∈ ({f} : Finset (Sym2 V)) := by rw [hSdiff]
    simpa only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,
      Finset.mem_singleton,Set.mem_sdiff,Set.mem_singleton_iff] using hh
  have hTdiffSet : T.edgeSet \ S.edgeSet = {e} := by
    ext g
    have hh : g ∈ T.edgeFinset \ S.edgeFinset ↔
        g ∈ ({e} : Finset (Sym2 V)) := by rw [hTdiff]
    simpa only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,
      Finset.mem_singleton,Set.mem_sdiff,Set.mem_singleton_iff] using hh
  have hset : S.edgeSet = (T.edgeSet \ {e}) ∪ {f} := by
    rw [← hTdiffSet,← hSdiffSet]
    ext g
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have hdel : SimpleGraph.fromEdgeSet (T.edgeSet \ {e}) = T.deleteEdges {e} := by
    calc
      _ = SimpleGraph.fromEdgeSet (T.deleteEdges {e}).edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]
      _ = T.deleteEdges {e} := (T.deleteEdges {e}).fromEdgeSet_edgeSet
  have hSeq : S = (T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f} := by
    calc
      S = SimpleGraph.fromEdgeSet S.edgeSet := S.fromEdgeSet_edgeSet.symm
      _ = SimpleGraph.fromEdgeSet ((T.edgeSet \ {e}) ∪ {f}) := by rw [hset]
      _ = (T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f} := by
        rw [SimpleGraph.fromEdgeSet_union,hdel]
  exact ⟨e,heT,heH,by rw [← hSeq]; exact hS⟩

/-- Every removed-edge set has at least as many distinct available tree exchanges. -/
theorem tree_exchange_neighborhood_card_le
    {V : Type*} [Fintype V] (T O : SimpleGraph V)
    (hT : T.IsTree) (hO : O.Connected)
    (D : Finset (Sym2 V)) (hD : D ⊆ T.edgeFinset \ O.edgeFinset) :
    D.card ≤ ((O.edgeFinset \ T.edgeFinset).filter (fun f =>
      ∃ e ∈ D, ((T.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree)).card := by
  classical
  let H := T.deleteEdges (D : Set (Sym2 V))
  let U := H ⊔ O
  have hHT : H ≤ T := T.deleteEdges_le _
  have hU : U.Connected := hO.mono le_sup_right
  obtain ⟨R,hHR,hRU,hR⟩ := hU.exists_isTree_le_of_le_of_isAcyclic
    (show H ≤ U from le_sup_left) (hT.isAcyclic.anti hHT)
  have hHE : H.edgeFinset = T.edgeFinset \ D :=
    SimpleGraph.edgeFinset_deleteEdges (G := T) D
  have hDT : D ⊆ T.edgeFinset := fun e he => (Finset.mem_sdiff.mp (hD he)).1
  have hHC : H.edgeFinset.card+D.card = T.edgeFinset.card := by
    rw [hHE]
    exact Finset.card_sdiff_add_card_eq_card hDT
  have hRc := hR.card_edgeFinset
  have hTc := hT.card_edgeFinset
  have hHRf : H.edgeFinset ⊆ R.edgeFinset := SimpleGraph.edgeFinset_mono hHR
  have hnew : (R.edgeFinset \ H.edgeFinset).card = D.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hHRf
    omega
  rw [← hnew]
  apply Finset.card_le_card
  intro f hf
  obtain ⟨hfR,hfH⟩ := Finset.mem_sdiff.mp hf
  have hfRe : f ∈ R.edgeSet := SimpleGraph.mem_edgeFinset.mp hfR
  have hfHe : f ∉ H.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using hfH
  have hfO : f ∈ O.edgeSet := by
    have hu := SimpleGraph.edgeSet_mono hRU hfRe
    change f ∈ (H ⊔ O).edgeSet at hu
    rw [SimpleGraph.edgeSet_sup] at hu
    exact hu.resolve_left hfHe
  have hfT : f ∉ T.edgeSet := by
    intro ht
    have hfD : f ∈ D := by
      by_contra hn
      apply hfHe
      change f ∈ (T.deleteEdges (D : Set (Sym2 V))).edgeSet
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨ht,hn⟩
    exact (Finset.mem_sdiff.mp (hD hfD)).2 (SimpleGraph.mem_edgeFinset.mpr hfO)
  have hFR : SimpleGraph.fromEdgeSet {f} ≤ R := by
    calc
      SimpleGraph.fromEdgeSet {f} ≤ SimpleGraph.fromEdgeSet R.edgeSet :=
        SimpleGraph.fromEdgeSet_mono (Set.singleton_subset_iff.mpr hfRe)
      _ = R := R.fromEdgeSet_edgeSet
  have hacyc : (H ⊔ SimpleGraph.fromEdgeSet {f}).IsAcyclic :=
    hR.isAcyclic.anti (sup_le hHR hFR)
  obtain ⟨e,heT,heH,hex⟩ := tree_exists_exchange_of_fixed_added_edge T H hT hHT f hfT
    (R.not_isDiag_of_mem_edgeSet hfRe) hacyc
  have heD : e ∈ D := by
    by_contra hn
    apply heH
    change e ∈ (T.deleteEdges (D : Set (Sym2 V))).edgeSet
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨heT,hn⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hfO,
      by simpa only [SimpleGraph.mem_edgeFinset] using hfT⟩,⟨e,heD,hex⟩⟩

/-- A simultaneous distinct exchange assignment,derived from Hall expansion.
The comparison graph need only be connected. No matching oracle is assumed. -/
theorem tree_exists_injective_exchange
    {V : Type*} [Fintype V] (T O : SimpleGraph V)
    (hT : T.IsTree) (hO : O.Connected) :
    ∃ f : {e // e ∈ T.edgeFinset \ O.edgeFinset} → Sym2 V,
      Function.Injective f ∧ ∀ e,
        f e ∈ O.edgeSet ∧ f e ∉ T.edgeSet ∧
          ((T.deleteEdges {e.val}) ⊔ SimpleGraph.fromEdgeSet {f e}).IsTree := by
  classical
  let I := {e // e ∈ T.edgeFinset \ O.edgeFinset}
  let N : I → Finset (Sym2 V) := fun e => (O.edgeFinset \ T.edgeFinset).filter
    (fun f => ((T.deleteEdges {e.val}) ⊔ SimpleGraph.fromEdgeSet {f}).IsTree)
  have hHall : ∀ s : Finset I, s.card ≤ (s.biUnion N).card := by
    intro s
    let D := s.image (fun e => e.val)
    have hD : D ⊆ T.edgeFinset \ O.edgeFinset := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact i.property
    have hc : D.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    rw [← hc]
    apply (tree_exchange_neighborhood_card_le T O hT hO D hD).trans
    apply Finset.card_le_card
    intro f hf
    obtain ⟨hf,⟨e,he,hex⟩⟩ := Finset.mem_filter.mp hf
    obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,Finset.mem_filter.mpr ⟨hf,?_⟩⟩
    simpa only [hie] using hex
  obtain ⟨f,hf,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  refine ⟨f,hf,?_⟩
  intro e
  obtain ⟨he,hex⟩ := Finset.mem_filter.mp (hmem e)
  obtain ⟨heO,heT⟩ := Finset.mem_sdiff.mp he
  exact ⟨SimpleGraph.mem_edgeFinset.mp heO,
    by simpa only [SimpleGraph.mem_edgeFinset] using heT,hex⟩

private theorem edgeSubset_edge_mem_iff
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (z : BitString m) (e : Sym2 V) :
    e ∈ (edgeSubsetGraph ends z).edgeSet ↔
      ∃ k, z k = true ∧ s((ends k).1,(ends k).2) = e := by
  rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact fun h => h.1
  · rintro ⟨k,hk,rfl⟩
    refine ⟨⟨k,hk,rfl⟩,?_⟩
    simpa only [Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop k

private theorem edgeSubset_pair_graph_eq
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t : BitString m) (i j : Fin m) (hti : t i = true) (htj : t j = false) :
    edgeSubsetGraph ends (mutateWithMask t {i,j}) =
      ((edgeSubsetGraph ends t).deleteEdges {s((ends i).1,(ends i).2)}) ⊔
        SimpleGraph.fromEdgeSet {s((ends j).1,(ends j).2)} := by
  classical
  let E := fun k : Fin m => s((ends k).1,(ends k).2)
  let f := E j
  have hej : E j = f := rfl
  have hmem (z : BitString m) (e : Sym2 V) :
      e ∈ (edgeSubsetGraph ends z).edgeSet ↔ ∃ k, z k = true ∧ E k = e :=
    edgeSubset_edge_mem_iff ends hnoloop z e
  have hji : j ≠ i := by intro h; subst j; simp [hti] at htj
  have hflipi : mutateWithMask t {i,j} i = false := by simp [mutateWithMask,hti]
  have hflipj : mutateWithMask t {i,j} j = true := by simp [mutateWithMask,htj]
  have hother (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
      mutateWithMask t {i,j} k = t k := by simp [mutateWithMask,hki,hkj]
  have hset : (edgeSubsetGraph ends (mutateWithMask t {i,j})).edgeSet =
      ((edgeSubsetGraph ends t).edgeSet \ {E i}) ∪ {f} := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,hk,hek⟩ := (hmem _ g).mp hg
      by_cases hki : k = i
      · subst k; rw [hflipi] at hk; contradiction
      by_cases hkj : k = j
      · subst k
        exact Or.inr (show g = f from hek.symm.trans hej)
      · apply Or.inl
        refine ⟨(hmem t g).mpr ⟨k,by rw [hother k hki hkj] at hk; exact hk,hek⟩,?_⟩
        intro he
        have hEq : E k = E i := hek.trans (Set.mem_singleton_iff.mp he)
        exact hki (hends hEq)
    · intro hg
      rcases hg with ⟨hgt,hgi⟩ | hgf
      · obtain ⟨k,hk,hek⟩ := (hmem t g).mp hgt
        have hki : k ≠ i := by intro h; subst k; exact hgi (by simpa using hek.symm)
        have hkj : k ≠ j := by intro h; subst k; simp [htj] at hk
        exact (hmem _ g).mpr ⟨k,by rw [hother k hki hkj]; exact hk,hek⟩
      · exact (hmem _ g).mpr ⟨j,hflipj,hej.trans (Set.mem_singleton_iff.mp hgf).symm⟩
  have hnd : f ∉ Sym2.diagSet := by
    simpa only [f,E,Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop j
  have hfs : ({f} : Set (Sym2 V)) \ Sym2.diagSet = {f} := by
    ext g
    constructor
    · exact fun h => h.1
    · intro hg
      refine ⟨hg,?_⟩
      have heq : g = f := Set.mem_singleton_iff.mp hg
      simpa only [heq] using hnd
  have hgraph : edgeSubsetGraph ends (mutateWithMask t {i,j}) =
      ((edgeSubsetGraph ends t).deleteEdges {E i}) ⊔ SimpleGraph.fromEdgeSet {f} := by
    apply SimpleGraph.edgeSet_injective
    rw [hset,SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_fromEdgeSet,hfs]
  exact hgraph

/-- Simultaneous source-coordinate exchanges with distinct actual pair masks. -/
theorem edgeSubset_tree_exists_injective_pair_exchange
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t o : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (ho : (edgeSubsetGraph ends o).Connected) :
    ∃ σ : {i : Fin m // t i = true ∧ o i = false} → Fin m,
      Function.Injective σ ∧
      Function.Injective (fun i => ({i.val,σ i} : MutationMask m)) ∧
      (∀ i, o (σ i) = true ∧ t (σ i) = false ∧
        (edgeSubsetGraph ends (mutateWithMask t {i.val,σ i})).IsTree) := by
  classical
  let E := fun i : Fin m => s((ends i).1,(ends i).2)
  let T := edgeSubsetGraph ends t
  let O := edgeSubsetGraph ends o
  let I := {i : Fin m // t i = true ∧ o i = false}
  let J := {e // e ∈ T.edgeFinset \ O.edgeFinset}
  have hmem (z : BitString m) (e : Sym2 V) :
      e ∈ (edgeSubsetGraph ends z).edgeSet ↔ ∃ k, z k = true ∧ E k = e :=
    edgeSubset_edge_mem_iff ends hnoloop z e
  have hEi (i : I) : E i.val ∈ T.edgeFinset \ O.edgeFinset := by
    apply Finset.mem_sdiff.mpr
    refine ⟨SimpleGraph.mem_edgeFinset.mpr
      ((hmem t (E i.val)).mpr ⟨i.val,i.property.1,rfl⟩),?_⟩
    intro he
    obtain ⟨k,hko,hke⟩ := (hmem o (E i.val)).mp (SimpleGraph.mem_edgeFinset.mp he)
    have hki : k = i.val := hends hke
    subst k
    rw [i.property.2] at hko
    contradiction
  let ρ : I → J := fun i => ⟨E i.val,hEi i⟩
  have hρ : Function.Injective ρ := by
    intro i j hij
    apply Subtype.ext
    apply hends
    exact congrArg Subtype.val hij
  obtain ⟨f,hf,hfex⟩ := tree_exists_injective_exchange T O ht ho
  have hrepr (i : I) : ∃ j : Fin m, o j = true ∧ E j = f (ρ i) :=
    (hmem o (f (ρ i))).mp (hfex (ρ i)).1
  choose σ hσo hσE using hrepr
  have hσinj : Function.Injective σ := by
    intro i j hij
    apply hρ
    apply hf
    calc
      f (ρ i) = E (σ i) := (hσE i).symm
      _ = E (σ j) := congrArg E hij
      _ = f (ρ j) := hσE j
  have hσt (i : I) : t (σ i) = false := by
    cases h : t (σ i) with
    | false => rfl
    | true => exact False.elim ((hfex (ρ i)).2.1
        ((hmem t (f (ρ i))).mpr ⟨σ i,h,hσE i⟩))
  have htree (i : I) : (edgeSubsetGraph ends (mutateWithMask t {i.val,σ i})).IsTree := by
    rw [edgeSubset_pair_graph_eq ends hends hnoloop t i.val (σ i) i.property.1 (hσt i)]
    have h := (hfex (ρ i)).2.2
    change ((T.deleteEdges {E i.val}) ⊔ SimpleGraph.fromEdgeSet {f (ρ i)}).IsTree at h
    rw [← hσE i] at h
    exact h
  have hmaskinj : Function.Injective (fun i : I => ({i.val,σ i} : MutationMask m)) := by
    intro i j hij
    dsimp only at hij
    have hi : i.val ∈ ({j.val,σ j} : MutationMask m) := by rw [← hij]; simp
    have hval : i.val = j.val := by
      rcases Finset.mem_insert.mp hi with he | he
      · exact he
      · have he' : i.val = σ j := Finset.mem_singleton.mp he
        have ht := i.property.1
        rw [he',hσt j] at ht
        contradiction
    exact Subtype.ext hval
  exact ⟨σ,hσinj,hmaskinj,fun i => ⟨hσo i,hσt i,htree i⟩⟩

private theorem matched_tree_cost_difference_le
    {m : ℕ} (t o : BitString m)
    (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (σ : {i : Fin m // t i = true ∧ o i = false} → Fin m)
    (hσ : Function.Injective σ)
    (hσo : ∀ i, o (σ i) = true)
    (hσt : ∀ i, t (σ i) = false) :
    (∑ j, if t j then w j else 0) - (∑ j, if o j then w j else 0) ≤
      ∑ i : {i : Fin m // t i = true ∧ o i = false}, (w i.val-w (σ i)) := by
  classical
  let I := {i : Fin m // t i = true ∧ o i = false}
  let A : Finset (Fin m) := Finset.univ.filter (fun j => t j = true ∧ o j = false)
  let B : Finset (Fin m) := Finset.univ.filter (fun j => o j = true ∧ t j = false)
  let C : BitString m → ℝ := fun x => ∑ j, if x j then w j else 0
  change C t-C o ≤ ∑ i : I, (w i.val-w (σ i))
  have hcost : C t-C o = (∑ j ∈ A, w j)-∑ j ∈ B, w j := by
    dsimp only [C,A,B]
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases ht : t j <;> cases ho : o j <;> simp_all
  have hAsum : (∑ j ∈ A, w j) = ∑ i : I, w i.val := by
    exact Finset.sum_subtype A (fun j => by simp [A]) w
  have himage : (Finset.univ : Finset I).image σ ⊆ B := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσo i,hσt i⟩
  have hmatched : (∑ i : I, w (σ i)) ≤ ∑ j ∈ B, w j := by
    calc
      (∑ i : I, w (σ i)) = ∑ j ∈ (Finset.univ : Finset I).image σ, w j := by
        rw [Finset.sum_image (by intro a _ b _ hab; exact hσ hab)]
      _ ≤ ∑ j ∈ B, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun j _ _ => hw j)
  calc
    C t-C o = (∑ i : I, w i.val)-∑ j ∈ B, w j := by rw [hcost,hAsum]
    _ ≤ (∑ i : I, w i.val)-∑ i : I, w (σ i) := sub_le_sub_left hmatched _
    _ = ∑ i : I, (w i.val-w (σ i)) := by rw [Finset.sum_sub_distrib]

private theorem tree_pair_selected_gain_ge
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (t : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (i j : Fin m) (hti : t i = true) (htj : t j = false)
    (hy : (edgeSubsetGraph ends (mutateWithMask t {i,j})).IsTree)
    (w : Fin m → ℝ) (penalty : ℝ) :
    w i-w j ≤ (∑ k, if t k then w k else 0)-
      ∑ k, if selectedAfterMask (edgeSubsetFitness ends w penalty) t {i,j} k then w k else 0 := by
  classical
  let y := mutateWithMask t {i,j}
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  have hij : i ≠ j := by intro h; subst j; rw [hti] at htj; contradiction
  have hp (k : Fin m) :
      (if y k then w k else 0)+(if k = i then w i else 0) =
        (if t k then w k else 0)+(if k = j then w j else 0) := by
    by_cases hki : k = i
    · subst k; simp [y,mutateWithMask,hti,hij]
    · by_cases hkj : k = j
      · subst k; simp [y,mutateWithMask,htj,hij.symm]
      · simp [y,mutateWithMask,hki,hkj]
  have hcost : C y+w i = C t+w j := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun k _ => hp k)
    simpa [C,Finset.sum_add_distrib] using h
  by_cases ha : Accepts (edgeSubsetFitness ends w penalty) t y
  · have hs : selectedAfterMask (edgeSubsetFitness ends w penalty) t {i,j} = y :=
      elitistSelect_of_accepts _ t y ha
    rw [hs]
    change w i-w j ≤ C t-C y
    linarith only [hcost]
  · have hs : selectedAfterMask (edgeSubsetFitness ends w penalty) t {i,j} = t :=
      elitistSelect_of_rejects _ t y ha
    have hc (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
        Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
      letI : Nonempty V := hz.nonempty
      exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
    have hct := hc t ht.connected
    have hcy := hc y hy.connected
    have hr : ¬ (-(penalty+C t) ≤ -(penalty+C y)) := by
      simpa only [Accepts,edgeSubsetFitness,hct,hcy,Nat.cast_one,mul_one] using ha
    rw [hs]
    change w i-w j ≤ C t-C t
    linarith only [hcost,not_le.mp hr]

/-- Actual selected gains of distinct matched tree-preserving pair masks
cover the cost excess,with the matching derived from Hall rather than assumed. -/
theorem edgeSubset_tree_exists_covering_selected_pair_gains
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t o : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (penalty : ℝ) :
    ∃ σ : {i : Fin m // t i = true ∧ o i = false} → Fin m,
      Function.Injective σ ∧
      Function.Injective (fun i => ({i.val,σ i} : MutationMask m)) ∧
      (∀ i, o (σ i) = true ∧ t (σ i) = false ∧
        (edgeSubsetGraph ends (mutateWithMask t {i.val,σ i})).IsTree) ∧
      (∑ i, ((∑ k, if t k then w k else 0) -
        ∑ k, if selectedAfterMask (edgeSubsetFitness ends w penalty) t {i.val,σ i} k
          then w k else 0)) ≥
        (∑ k, if t k then w k else 0) - ∑ k, if o k then w k else 0 := by
  classical
  obtain ⟨σ,hσ,hmask,hpairs⟩ :=
    edgeSubset_tree_exists_injective_pair_exchange ends hends hnoloop t o ht ho
  refine ⟨σ,hσ,hmask,hpairs,?_⟩
  apply (matched_tree_cost_difference_le t o w hw σ hσ
    (fun i => (hpairs i).1) (fun i => (hpairs i).2.1)).trans
  apply Finset.sum_le_sum
  intro i _
  exact tree_pair_selected_gain_ge ends t ht i.val (σ i) i.property.1
    (hpairs i).2.1 (hpairs i).2.2 w penalty

/-- Actual tree cost drift under the original normalized mask law uses the
specified pair probability alone. All omitted mask gains are nonnegative;
no singleton minimum,positive rate or tree-trajectory premise is assumed. -/
theorem edgeSubset_tree_weight_drift_ge
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t o : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    law.weight {i,j}*(C t-C o) ≤ C t-
      expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C t := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let q : ℝ := law.weight {i,j}
  let gain : MutationMask m → ℝ := fun M => C t-C (selectedAfterMask fit t M)
  obtain ⟨σ,_hσ,hmask,hpairs,hcover⟩ :=
    edgeSubset_tree_exists_covering_selected_pair_gains ends hends hnoloop t o ht ho w hw penalty
  let I := {i : Fin m // t i = true ∧ o i = false}
  let f : I → MutationMask m := fun i => {i.val,σ i}
  let S : Finset (MutationMask m) := Finset.univ.image f
  have hq : 0 ≤ q := law.weight_nonneg _
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w hw penalty hpenalty t ht.connected M).2
  have hweight (a : I) : law.weight (f a) = q := by
    have hne : a.val ≠ σ a := by
      intro he
      have hh := a.property.1
      rw [he,(hpairs a).2.1] at hh
      contradiction
    have hc : (f a).card = 2 := Finset.card_pair hne
    exact law.card_invariant (by rw [hc,Finset.card_pair hij])
  have hsum : q*(C t-C o) ≤ ∑ M, law.weight M*gain M := by
    calc
      q*(C t-C o) ≤ q*∑ i : I, gain (f i) :=
        mul_le_mul_of_nonneg_left hcover hq
      _ = ∑ i : I, law.weight (f i)*gain (f i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hweight i]
      _ = ∑ M ∈ S, law.weight M*gain M := by
        dsimp only [S]
        rw [Finset.sum_image]
        exact fun i _ j _ he => hmask he
      _ ≤ ∑ M, law.weight M*gain M := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro M _ _
        exact mul_nonneg (law.weight_nonneg M) (hgain M)
  have heq : (∑ M, law.weight M*gain M) =
      C t-expectedValueAfter (law.transition fit) C t := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit t) C
    change (∑ M, law.weight M*(C t-C (selectedAfterMask fit t M))) =
      C t-∑ y, pushforwardWeight law.weight (selectedAfterMask fit t) y*C y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- The actual normalized two-bit RLS transition has the source tree-cost drift. -/
theorem edgeSubset_twoBit_weight_drift_ge
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t o : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    (2/((m : ℝ)*((m : ℝ)-1)))*(C t-C o) ≤ C t-
      expectedValueAfter ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
        (edgeSubsetFitness ends w penalty)) C t := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i,j] at hv
  have h := edgeSubset_tree_weight_drift_ge ends hends hnoloop t o ht ho w hw
    penalty hpenalty (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm) i j hij
  simpa only [StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight,
    Finset.card_pair hij,if_true] using h

/-- Before a tree parent reaches the threshold,an actual pair query succeeds
exactly when its selected successor succeeds. Rejected queries remain present. -/
theorem edgeSubset_pair_raw_query_target_iff_selected
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (L : ℝ) (hbad : L < (∑ i, if x i then w i else 0))
    (mask : MutationMask m) (hmask : mask.card = 2) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let child := mutateWithMask x mask
    C (selectedAfterMask (edgeSubsetFitness ends w penalty) x mask) ≤ L ↔
      (edgeSubsetGraph ends child).IsTree ∧ C child ≤ L := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let f := edgeSubsetFitness ends w penalty
  let y := mutateWithMask x mask
  let z := selectedAfterMask f x mask
  change C z ≤ L ↔ (edgeSubsetGraph ends y).IsTree ∧ C y ≤ L
  change L < C x at hbad
  have hzTree : (edgeSubsetGraph ends z).IsTree :=
    edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop
      w hw penalty hpenalty x hx mask (Or.inr hmask)
  constructor
  · intro hgood
    by_cases ha : Accepts f x y
    · have hz : z = y := elitistSelect_of_accepts f x y ha
      rw [hz] at hzTree hgood
      exact ⟨hzTree,hgood⟩
    · have hz : z = x := elitistSelect_of_rejects f x y ha
      rw [hz] at hgood
      exact False.elim ((not_le_of_gt hbad) hgood)
  · rintro ⟨hyTree,hyCost⟩
    have hcard (a : BitString m) (ha : (edgeSubsetGraph ends a).Connected) :
        Nat.card (edgeSubsetGraph ends a).ConnectedComponent = 1 := by
      letI : Nonempty V := ha.nonempty
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨ha.preconnected.subsingleton_connectedComponent,inferInstance⟩
    have hfit : f x < f y := by
      dsimp only [f,edgeSubsetFitness]
      rw [hcard x hx.connected,hcard y hyTree.connected]
      simp only [Nat.cast_one,mul_one]
      change -(penalty+C x) < -(penalty+C y)
      linarith only [hbad,hyCost]
    have hz : z = y := elitistSelect_of_accepts f x y hfit.le
    rw [hz]
    exact hyCost

/-- Construct one intrinsic minimum tree and all finite attained target
thresholds,with an explicit all-tree-target branch. No gap oracle is assumed. -/
theorem edgeSubset_exists_minimum_tree_attainable_thresholds
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun x : BitString m => ∑ i, if x i then w i else 0
    ∃ o : BitString m,
      (edgeSubsetGraph ends o).IsTree ∧
      (∀ x : BitString m, (edgeSubsetGraph ends x).Connected → C o ≤ C x) ∧
      ∀ k : ℝ, 0 ≤ k →
        (∀ x : BitString m, (edgeSubsetGraph ends x).IsTree → C x-C o ≤ k) ∨
        ∃ a : ℝ, k < a ∧
          (∃ x : BitString m, (edgeSubsetGraph ends x).IsTree ∧ C x-C o = a) ∧
          ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
            (C x-C o ≤ k ↔ C x-C o < a) := by
  classical
  let C : BitString m → ℝ := fun x => ∑ i, if x i then w i else 0
  obtain ⟨o,ho,hmin⟩ := edgeSubset_exists_minimum_connected_tree ends w hw hambient
  refine ⟨o,ho,hmin,?_⟩
  intro k _hk
  let S : Finset (BitString m) := Finset.univ.filter
    (fun x => (edgeSubsetGraph ends x).IsTree ∧ k < C x-C o)
  by_cases hS : S.Nonempty
  · obtain ⟨z,hz,hzmin⟩ := Finset.exists_min_image S (fun x => C x-C o) hS
    have hzdata : (edgeSubsetGraph ends z).IsTree ∧ k < C z-C o :=
      (Finset.mem_filter.mp hz).2
    refine Or.inr ⟨C z-C o,hzdata.2,⟨z,hzdata.1,rfl⟩,?_⟩
    intro x hx
    constructor
    · intro hle
      exact hle.trans_lt hzdata.2
    · intro hlt
      by_contra hn
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,lt_of_not_ge hn⟩
      exact (not_le_of_gt hlt) (hzmin x hxS)
  · refine Or.inl ?_
    intro x hx
    by_contra hn
    apply hS
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,lt_of_not_ge hn⟩⟩

private theorem edgeSubset_twoBit_finiteHorizon_congr_on_trees
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (s t : Set (BitString m))
    [DecidablePred (fun z => z ∈ s)] [DecidablePred (fun z => z ∈ t)]
    (hagree : ∀ z, (edgeSubsetGraph ends z).IsTree → (z ∈ s ↔ z ∈ t))
    (N : ℕ) (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    finiteHorizonRuntime ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty)) s N x =
    finiteHorizonRuntime ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty)) t N x := by
  classical
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    by_cases hs : x ∈ s
    · have ht : x ∈ t := (hagree x hx).mp hs
      rw [finiteHorizonRuntime_succ_of_mem _ s N x hs,
        finiteHorizonRuntime_succ_of_mem _ t N x ht]
    · have ht : x ∉ t := fun h => hs ((hagree x hx).mpr h)
      rw [finiteHorizonRuntime_succ_of_not_mem _ s N x hs,
        finiteHorizonRuntime_succ_of_not_mem _ t N x ht]
      congr 1
      unfold expectedValueAfter
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : (edgeSubsetGraph ends y).IsTree
      · rw [ih y hy]
      · rw [edgeSubset_twoBit_transition_non_tree ends hends hnoloop
          w hw penalty hpenalty hm x y hx hy]
        simp

private theorem edgeSubset_twoBit_runtime_bound_of_attained
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (o : BitString m) (ho : (edgeSubsetGraph ends o).IsTree)
    (hopt : ∀ z, (edgeSubsetGraph ends z).Connected →
      (∑ i, if o i then w i else 0) ≤ ∑ i, if z i then w i else 0)
    (k : ℝ) (hk : 0 ≤ k) (a : ℝ) (hka : k < a)
    (hsep : ∀ z, (edgeSubsetGraph ends z).IsTree →
      ((∑ i, if z i then w i else 0)-(∑ i, if o i then w i else 0) ≤ k ↔
        (∑ i, if z i then w i else 0)-(∑ i, if o i then w i else 0) < a))
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    runtimeSup ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤
      ENNReal.ofReal (if C x-C o ≤ k then 0 else
        ((m : ℝ)*((m : ℝ)-1)/2)*(1+Real.log ((C x-C o)/a))) := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let G := fun z : BitString m => C z-C o
  let W := fun z : BitString m => if (edgeSubsetGraph ends z).IsTree ∧ k < G z then G z else 0
  let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
    (edgeSubsetFitness ends w penalty)
  let δ : ℝ := 2/((m : ℝ)*((m : ℝ)-1))
  have hP : IsStochastic P := StaticUnaryUnbiasedMutation.transition_stochastic _ _
  have ha : 0 < a := lt_of_le_of_lt hk hka
  have hδ : 0 < δ := by
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_pos (by norm_num) (mul_pos (by linarith only [hmR]) (by linarith only [hmR]))
  have hW : ∀ z, 0 ≤ W z := by
    intro z
    dsimp only [W]
    split_ifs with hz
    · exact le_trans hk hz.2.le
    · exact le_rfl
  have hactive (z : BitString m) (hp : 0 < W z) :
      (edgeSubsetGraph ends z).IsTree ∧ k < G z := by
    by_contra hn
    have hz : W z = 0 := if_neg hn
    rw [hz] at hp
    exact lt_irrefl _ hp
  have hminimum : ∀ z, z ∉ realPotentialTarget W → a ≤ W z := by
    intro z hz
    have hact : (edgeSubsetGraph ends z).IsTree ∧ k < G z := by
      by_contra hn
      apply hz
      change W z = 0
      exact if_neg hn
    have hn : ¬ G z < a := by
      intro hlt
      exact (not_le_of_gt hact.2) ((hsep z hact.1).mpr hlt)
    rw [show W z = G z from if_pos hact]
    exact not_lt.mp hn
  have hWle (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : W z ≤ G z := by
    by_cases hact : (edgeSubsetGraph ends z).IsTree ∧ k < G z
    · rw [show W z = G z from if_pos hact]
    · rw [show W z = 0 from if_neg hact]
      exact sub_nonneg.mpr (hopt z hz.connected)
  have hmult : HasMultiplicativeDriftLowerBound P W δ := by
    intro z hp
    have hact := hactive z hp
    have he : expectedValueAfter P W z ≤ expectedValueAfter P G z := by
      unfold expectedValueAfter
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : (edgeSubsetGraph ends y).IsTree
      · exact mul_le_mul_of_nonneg_left (hWle y hy) (hP.1 z y)
      · have hp0 : P z y = 0 := edgeSubset_twoBit_transition_non_tree ends hends hnoloop
          w hw penalty hpenalty hm z y hact.1 hy
        rw [hp0]
        simp
    have hshift : expectedValueAfter P G z = expectedValueAfter P C z-C o := by
      unfold expectedValueAfter
      simp_rw [G,mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hP.2 z,one_mul]
    have hd := edgeSubset_twoBit_weight_drift_ge ends hends hnoloop z o hact.1 ho.connected
      w (fun i => (hw i).le) penalty hpenalty hm
    change δ*G z ≤ C z-expectedValueAfter P C z at hd
    have hg : G z-expectedValueAfter P G z = C z-expectedValueAfter P C z := by
      rw [hshift]
      dsimp only [G]
      ring
    rw [← hg] at hd
    change δ*W z ≤ W z-expectedValueAfter P W z
    rw [show W z = G z from if_pos hact]
    linarith only [hd,he]
  have hagree (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) :
      z ∈ realPotentialTarget W ↔ z ∈ {y | (edgeSubsetGraph ends y).IsTree ∧ C y ≤ C o+k} := by
    change W z = 0 ↔ (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k
    by_cases hzk : G z ≤ k
    · have hn : ¬ k < G z := not_lt_of_ge hzk
      have hwz : W z = 0 := if_neg (by exact fun h => hn h.2)
      have hc : C z ≤ C o+k := by dsimp only [G] at hzk; linarith only [hzk]
      exact ⟨fun _ => ⟨hz,hc⟩,fun _ => hwz⟩
    · have hg : k < G z := lt_of_not_ge hzk
      have hp : 0 < G z := lt_of_le_of_lt hk hg
      have hwz : W z = G z := if_pos ⟨hz,hg⟩
      constructor
      · intro hzero
        rw [hwz] at hzero
        exact False.elim ((ne_of_gt hp) hzero)
      · rintro ⟨_,hc⟩
        have hle : G z ≤ k := by dsimp only [G]; linarith only [hc]
        exact False.elim (hzk hle)
  have hcongr : runtimeSup P (realPotentialTarget W) x =
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x := by
    unfold runtimeSup
    congr 1
    funext N
    exact congrArg ENNReal.ofReal (edgeSubset_twoBit_finiteHorizon_congr_on_trees
      ends hends hnoloop w hw penalty hpenalty hm _ _ hagree N x hx)
  have hbound := multiplicativeDrift_runtimeSup_le P W δ a hP hδ ha hW hminimum hmult x
  have hcertificate : multiplicativeDriftRuntime δ a W x =
      if G x ≤ k then 0 else ((m : ℝ)*((m : ℝ)-1)/2)*(1+Real.log (G x/a)) := by
    by_cases hg : G x ≤ k
    · have hn : ¬ k < G x := not_lt_of_ge hg
      have hwx : W x = 0 := if_neg (by exact fun h => hn h.2)
      simp [multiplicativeDriftRuntime,additiveDriftRuntime,
        multiplicativeDriftPotential,hwx,hg]
    · have hp : 0 < G x := lt_of_le_of_lt hk (lt_of_not_ge hg)
      have hwx : W x = G x := if_pos ⟨hx,lt_of_not_ge hg⟩
      have hne : W x ≠ 0 := by rw [hwx]; exact ne_of_gt hp
      rw [if_neg hg,multiplicativeDriftRuntime_eq_log_ratio W δ a (ne_of_gt ha) x hne,hwx]
      dsimp only [δ]
      rw [inv_div]
  rw [hcongr,hcertificate] at hbound
  exact hbound

/-- Actual pair-only RLS selected-state runtime to the literal tree-and-cost
target,with optimum and attained real gap constructed rather than supplied. -/
theorem edgeSubset_twoBit_exists_tree_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ k : ℝ, 0 ≤ k →
        (∀ x, (edgeSubsetGraph ends x).IsTree →
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x = 0) ∨
        ∃ a : ℝ, k < a ∧
          (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C o = a) ∧
          ∀ x, (edgeSubsetGraph ends x).IsTree →
            runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤
              ENNReal.ofReal (if C x-C o ≤ k then 0 else
                ((m : ℝ)*((m : ℝ)-1)/2)*(1+Real.log ((C x-C o)/a))) := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
    (edgeSubsetFitness ends w penalty)
  obtain ⟨o,ho,hopt,hthresholds⟩ :=
    edgeSubset_exists_minimum_tree_attainable_thresholds ends w hw hambient
  refine ⟨o,ho,hopt,?_⟩
  intro k hk
  rcases hthresholds k hk with hall | ⟨a,hka,hatt,hsep⟩
  · refine Or.inl ?_
    intro x hx
    have hc : C x ≤ C o+k := by
      have h := hall x hx
      change C x-C o ≤ k at h
      linarith only [h]
    have hxmem : x ∈ {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} := ⟨hx,hc⟩
    have hzero : ∀ N, finiteHorizonRuntime P
        {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} N x = 0 := by
      intro N
      cases N with
      | zero => rfl
      | succ N => exact finiteHorizonRuntime_succ_of_mem _ _ N x hxmem
    change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x = 0
    unfold runtimeSup
    simp only [hzero,ENNReal.ofReal_zero,iSup_const]
  · refine Or.inr ⟨a,hka,hatt,?_⟩
    intro x hx
    exact edgeSubset_twoBit_runtime_bound_of_attained ends hends hnoloop w hw penalty hpenalty
      hm o ho hopt k hk a hka hsep x hx

open MeasureTheory
open scoped ENNReal

/-- Actual selected parent and last evaluated query,retaining rejected offspring. -/
noncomputable def edgeSubset_twoBit_queryTransition
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (hm : 2 ≤ m) :
    TransitionMatrix (BitString m × BitString m) :=
  finiteRandomTransition
    (fun _ M => (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).weight M)
    (fun a M =>
      (selectedAfterMask (edgeSubsetFitness ends w penalty) a.1 M,mutateWithMask a.1 M))

/-- The original pair law induces a normalized actual parent/query kernel. -/
theorem edgeSubset_twoBit_queryTransition_stochastic
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (hm : 2 ≤ m) :
    IsStochastic (edgeSubset_twoBit_queryTransition ends w penalty hm) := by
  unfold edgeSubset_twoBit_queryTransition
  apply finiteRandomTransition_stochastic
  · intro a M
    exact (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).weight_nonneg M
  · intro a
    exact (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).weight_sum

private theorem edgeSubset_twoBit_joint_finiteHorizon_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m) (L : ℝ)
    (N : ℕ) (a : BitString m × BitString m)
    (ha : (edgeSubsetGraph ends a.1).IsTree)
    (hrel : (∑ i, if a.1 i then w i else 0) ≤ L ↔
      (edgeSubsetGraph ends a.2).IsTree ∧ (∑ i, if a.2 i then w i else 0) ≤ L) :
    finiteHorizonRuntime (edgeSubset_twoBit_queryTransition ends w penalty hm)
      {b | (edgeSubsetGraph ends b.2).IsTree ∧ (∑ i, if b.2 i then w i else 0) ≤ L} N a =
    finiteHorizonRuntime ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty)) {x | (∑ i, if x i then w i else 0) ≤ L} N a.1 := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let law := StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm
  let step : (BitString m × BitString m) → MutationMask m → BitString m × BitString m :=
    fun a M => (selectedAfterMask fit a.1 M,mutateWithMask a.1 M)
  let J := edgeSubset_twoBit_queryTransition ends w penalty hm
  let P := law.transition fit
  let Q : Set (BitString m × BitString m) := {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ L}
  let S : Set (BitString m) := {x | C x ≤ L}
  change C a.1 ≤ L ↔ (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ L at hrel
  change finiteHorizonRuntime J Q N a = finiteHorizonRuntime P S N a.1
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    by_cases hc : C a.1 ≤ L
    · have hq : a ∈ Q := hrel.mp hc
      rw [finiteHorizonRuntime_succ_of_mem J Q N a hq,
        finiteHorizonRuntime_succ_of_mem P S N a.1 hc]
    · have hq : a ∉ Q := fun h => hc (hrel.mpr h)
      rw [finiteHorizonRuntime_succ_of_not_mem J Q N a hq,
        finiteHorizonRuntime_succ_of_not_mem P S N a.1 hc]
      congr 1
      unfold expectedValueAfter
      change (∑ b, pushforwardWeight law.weight (step a) b*finiteHorizonRuntime J Q N b) =
        ∑ x, pushforwardWeight law.weight (selectedAfterMask fit a.1) x*finiteHorizonRuntime P S N x
      rw [pushforwardWeight_expectation,pushforwardWeight_expectation]
      apply Finset.sum_congr rfl
      intro M _
      by_cases hM : M.card = 2
      · have ht : (edgeSubsetGraph ends (step a M).1).IsTree :=
          edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop w hw penalty hpenalty
            a.1 ha M (Or.inr hM)
        have hr : C (step a M).1 ≤ L ↔
            (edgeSubsetGraph ends (step a M).2).IsTree ∧ C (step a M).2 ≤ L :=
          edgeSubset_pair_raw_query_target_iff_selected ends hends hnoloop w hw penalty hpenalty
            a.1 ha L (lt_of_not_ge hc) M hM
        exact congrArg (fun r : ℝ => law.weight M*r) (ih (step a M) ht hr)
      · have hz : law.weight M = 0 := by
          change (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).weight M = 0
          rw [StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight,if_neg hM]
        rw [hz]
        simp

/-- The actual last-query first-hit clock agrees with the literal selected
state target clock from a tree,including initially successful and infinite runs. -/
theorem edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (L : ℝ) (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    runtimeSup (edgeSubset_twoBit_queryTransition ends w penalty hm)
      {a | (edgeSubsetGraph ends a.2).IsTree ∧
        (∑ i, if a.2 i then w i else 0) ≤ L} (x,x) =
    runtimeSup ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧
        (∑ i, if z i then w i else 0) ≤ L} x := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let J := edgeSubset_twoBit_queryTransition ends w penalty hm
  let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty)
  let Q : Set (BitString m × BitString m) := {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ L}
  have heq : runtimeSup J Q (x,x) = runtimeSup P {z | C z ≤ L} x := by
    unfold runtimeSup
    congr 1
    funext N
    apply congrArg ENNReal.ofReal
    exact edgeSubset_twoBit_joint_finiteHorizon_eq ends hends hnoloop w hw penalty hpenalty hm
      L N (x,x) hx ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
  exact heq.trans (edgeSubset_twoBit_runtimeSup_tree_target_eq ends hends hnoloop
    w hw penalty hpenalty hm L x hx)

/-- Actual physical evaluation mean,including the initial query,is the
selected-state literal-target runtime plus one,with infinity preserved. -/
theorem edgeSubset_twoBit_rawQuery_evaluationMean_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : 2 ≤ m)
    (L : ℝ) (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime
        {a | (edgeSubsetGraph ends a.2).IsTree ∧
          (∑ i, if a.2 i then w i else 0) ≤ L} (x,x) path + 1
      ∂transitionTrajectoryMeasure (edgeSubset_twoBit_queryTransition ends w penalty hm)
        (edgeSubset_twoBit_queryTransition_stochastic ends w penalty hm) (x,x)) =
    runtimeSup ((StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧
        (∑ i, if z i then w i else 0) ≤ L} x + 1 := by
  classical
  rw [MeasureTheory.lintegral_add_right _ measurable_const]
  rw [transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup]
  rw [edgeSubset_twoBit_rawQuery_runtimeSup_tree_target_eq ends hends hnoloop
    w hw penalty hpenalty hm L x hx]
  simp

private theorem edgeSubset_tree_cost_le_wmax
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (wmax : ℝ) (hwmax : ∀ i, w i ≤ wmax)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
    (∑ i, if x i then w i else 0) ≤ ((Nat.card V-1 : ℕ) : ℝ)*wmax := by
  classical
  have hcount : oneCount x = Nat.card V-1 := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hx).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop x] at hc
    omega
  calc
    (∑ i, if x i then w i else 0) ≤ ∑ i, (bitValue (x i) : ℝ)*wmax := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : x i = true
      · simpa [hi,bitValue] using hwmax i
      · simp [hi,bitValue]
    _ = (oneCount x : ℝ)*wmax := by
      rw [← Finset.sum_mul]
      simp only [oneCount,Nat.cast_sum]
    _ = ((Nat.card V-1 : ℕ) : ℝ)*wmax := by rw [hcount]

/-- Construct the actual attained maximum edge weight and derive the initial
cost-gap envelope from source-valid tree edge counts,no maximum oracle. -/
theorem edgeSubset_exists_initial_weight_envelope
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < m) :
    ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
      ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
        ∀ o : BitString m,
          (∑ i, if x i then w i else 0)-(∑ i, if o i then w i else 0) ≤
            ((Nat.card V-1 : ℕ) : ℝ)*wmax := by
  classical
  have hU : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,_hi,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) w hU
  refine ⟨w i,⟨i,rfl⟩,(fun j => hmax j (Finset.mem_univ _)),?_⟩
  intro x hx o
  have hb := edgeSubset_tree_cost_le_wmax ends hends hnoloop w (w i)
    (fun j => hmax j (Finset.mem_univ _)) x hx
  have ho : 0 ≤ ∑ j, if o j then w j else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hw j
    · exact le_rfl
  linarith only [hb,ho]

private theorem integer_edgeCost_gap_ge_succ
    {m : ℕ} (W : Fin m → ℤ) (x o : BitString m) (k : ℕ)
    (hgap : (k : ℝ) < (∑ i, if x i then (W i : ℝ) else 0)-
      ∑ i, if o i then (W i : ℝ) else 0) :
    (k : ℝ)+1 ≤ (∑ i, if x i then (W i : ℝ) else 0)-
      ∑ i, if o i then (W i : ℝ) else 0 := by
  classical
  have hcast (z : BitString m) :
      ((∑ i, if z i then W i else 0 : ℤ) : ℝ) =
        ∑ i, if z i then (W i : ℝ) else 0 := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : z i = true <;> simp [hz]
  let d : ℤ := (∑ i, if x i then W i else 0)-∑ i, if o i then W i else 0
  have hd : (d : ℝ) = (∑ i, if x i then (W i : ℝ) else 0)-
      ∑ i, if o i then (W i : ℝ) else 0 := by
    dsimp only [d]
    rw [Int.cast_sub,hcast x,hcast o]
  have hdi : (k : ℤ) < d := by
    exact_mod_cast (show (k : ℝ) < (d : ℝ) by rw [hd]; exact hgap)
  have hds : (k : ℤ)+1 ≤ d := by omega
  have hr : (k : ℝ)+1 ≤ (d : ℝ) := by exact_mod_cast hds
  exact hr.trans_eq hd

/-- Actual positive-integer-weight pair RLS has the discrete source logarithmic
bound for additional queries and physical evaluations including initialization.
The optimum and actual maximum are constructed;targets already reached stay0/1. -/
theorem edgeSubset_twoBit_integer_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition
      (edgeSubsetFitness ends w penalty)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
        let R := fun (k : ℕ) (x : BitString m) =>
          if C x-C o ≤ (k : ℝ) then 0 else
            ((m : ℝ)*((m : ℝ)-1)/2)*(1+Real.log (B/((k : ℝ)+1)))
        ∀ (k : ℕ) (x : BitString m), (edgeSubsetGraph ends x).IsTree →
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤
            ENNReal.ofReal (R k x) ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+(k : ℝ)} (x,x) path + 1
            ∂transitionTrajectoryMeasure (edgeSubset_twoBit_queryTransition ends w penalty hm)
              (edgeSubset_twoBit_queryTransition_stochastic ends w penalty hm) (x,x)) ≤
            ENNReal.ofReal (R k x)+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let P := (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).transition (edgeSubsetFitness ends w penalty)
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,hbounds⟩ := edgeSubset_twoBit_exists_tree_runtime_bound
    ends hends hnoloop w hwR penalty hpenalty hm hambient
  obtain ⟨wmax,hmaximum,hmax,henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun i => (hwR i).le) (by omega)
  let B : ℝ := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let G := fun z : BitString m => C z-C o
  let coeff : ℝ := (m : ℝ)*((m : ℝ)-1)/2
  let R := fun (k : ℕ) (x : BitString m) =>
    if G x ≤ (k : ℝ) then 0 else coeff*(1+Real.log (B/((k : ℝ)+1)))
  have hcoeff : 0 ≤ coeff := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hmR)) (by norm_num)
  refine ⟨o,ho,hopt,wmax,hmaximum,hmax,?_⟩
  dsimp only
  intro k x hx
  have hsel : runtimeSup P
      {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤ ENNReal.ofReal (R k x) := by
    rcases hbounds (k : ℝ) (Nat.cast_nonneg k) with hall | ⟨a,hka,hatt,hbound⟩
    · have hz := hall x hx
      change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x = 0 at hz
      rw [hz]
      exact bot_le
    · have ha1 : (k : ℝ)+1 ≤ a := by
        obtain ⟨z,_hz,hza⟩ := hatt
        change C z-C o = a at hza
        have hgap : (k : ℝ) < C z-C o := by rw [hza]; exact hka
        have hh := integer_edgeCost_gap_ge_succ W z o k hgap
        change (k : ℝ)+1 ≤ C z-C o at hh
        rw [hza] at hh
        exact hh
      have hb := hbound x hx
      change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+(k : ℝ)} x ≤
        ENNReal.ofReal (if G x ≤ (k : ℝ) then 0 else coeff*(1+Real.log (G x/a))) at hb
      apply hb.trans
      apply ENNReal.ofReal_le_ofReal
      by_cases hg : G x ≤ (k : ℝ)
      · simp [R,hg]
      · have hK : 0 < (k : ℝ)+1 := by positivity
        have ha : 0 < a := hK.trans_le ha1
        have hG : 0 < G x := lt_of_le_of_lt (Nat.cast_nonneg k) (lt_of_not_ge hg)
        have hGB : G x ≤ B := henvelope x hx o
        have hratio : G x/a ≤ B/((k : ℝ)+1) :=
          (div_le_div_of_nonneg_left hG.le hK ha1).trans
            ((div_le_div_iff_of_pos_right hK).mpr hGB)
        have hlog : Real.log (G x/a) ≤ Real.log (B/((k : ℝ)+1)) :=
          Real.log_le_log (div_pos hG ha) hratio
        simp only [R,if_neg hg]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hlog) hcoeff
  refine ⟨hsel,?_⟩
  rw [edgeSubset_twoBit_rawQuery_evaluationMean_eq ends hends hnoloop w hwR
    penalty hpenalty hm (C o+(k : ℝ)) x hx]
  exact add_le_add hsel (le_refl (1 : ENNReal))

private theorem connected_selected_gain_ge_raw
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (M : MutationMask m) (hy : (edgeSubsetGraph ends (mutateWithMask x M)).Connected)
    (w : Fin m → ℝ) (penalty : ℝ) :
    (∑ k, if x k then w k else 0)-(∑ k, if mutateWithMask x M k then w k else 0) ≤
      (∑ k, if x k then w k else 0)-
        ∑ k, if selectedAfterMask (edgeSubsetFitness ends w penalty) x M k then w k else 0 := by
  classical
  let y := mutateWithMask x M
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  by_cases ha : Accepts (edgeSubsetFitness ends w penalty) x y
  · rw [show selectedAfterMask (edgeSubsetFitness ends w penalty) x M = y from
      elitistSelect_of_accepts _ x y ha]
  · have hc (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
        Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
      letI : Nonempty V := hz.nonempty
      exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
    have hr : ¬ (-(penalty+C x) ≤ -(penalty+C y)) := by
      simpa only [Accepts,edgeSubsetFitness,hc x hx,hc y hy,Nat.cast_one,mul_one] using ha
    rw [show selectedAfterMask (edgeSubsetFitness ends w penalty) x M = x from
      elitistSelect_of_rejects _ x y ha]
    change C x-C y ≤ C x-C x
    linarith only [not_le.mp hr]

/-- From any actual connected genotype,distinct singleton/pair mutation masks
have total selected weight gain covering its excess over any connected comparison.
The masks and their connected raw children are constructed from an internal tree
subset and Hall exchange matching;neither is supplied as a certificate. -/
theorem edgeSubset_connected_exists_covering_selected_gains
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (x o : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (penalty : ℝ) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    ∃ S : Finset (MutationMask m),
      (∀ M ∈ S, (M.card = 1 ∨ M.card = 2) ∧
        (edgeSubsetGraph ends (mutateWithMask x M)).Connected) ∧
      C x-C o ≤ ∑ M ∈ S, (C x-C (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)) := by
  classical
  dsimp only
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let gain := fun M : MutationMask m => C x-C (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)
  obtain ⟨t,hsub,ht,hextra,hextrasum⟩ :=
    edgeSubset_exists_tree_with_extra_deletion_surplus ends w hw penalty x hx
  obtain ⟨σ,hσ,_hpairinj,hpairs⟩ :=
    edgeSubset_tree_exists_injective_pair_exchange ends hends hnoloop t o ht ho
  let E := {i : Fin m // x i = true ∧ t i = false}
  let I := {i : Fin m // t i = true ∧ o i = false}
  let mask : I → MutationMask m := fun i => if x (σ i) = true then {i.val} else {i.val,σ i}
  have hxi (i : I) : x i.val = true := hsub i.val i.property.1
  have hij (i : I) : i.val ≠ σ i := by
    intro h
    have hh := i.property.1
    rw [h,(hpairs i).2.1] at hh
    contradiction
  have hchild (i : I) : (edgeSubsetGraph ends (mutateWithMask x (mask i))).Connected := by
    apply (hpairs i).2.2.connected.mono
    intro a b hab
    change (∃ k, mutateWithMask t {i.val,σ i} k = true ∧
      s((ends k).1,(ends k).2) = s(a,b)) ∧ a ≠ b at hab
    obtain ⟨⟨k,hk,he⟩,hne⟩ := hab
    refine ⟨⟨k,?_,he⟩,hne⟩
    by_cases hki : k = i.val
    · subst k
      simp [mutateWithMask,i.property.1] at hk
    · by_cases hkj : k = σ i
      · subst k
        by_cases hj : x (σ i) = true
        · simp [mask,hj,mutateWithMask,(hij i).symm]
        · simp [mask,hj,mutateWithMask]
      · have htk : t k = true := by simpa [mutateWithMask,hki,hkj] using hk
        by_cases hj : x (σ i) = true <;>
          simp [mask,hj,mutateWithMask,hki,hkj,hsub k htk]
  have hgain (i : I) : w i.val-w (σ i) ≤ gain (mask i) := by
    apply le_trans _ (connected_selected_gain_ge_raw ends x hx (mask i) (hchild i) w penalty)
    let y := mutateWithMask x (mask i)
    change w i.val-w (σ i) ≤ C x-C y
    by_cases hj : x (σ i) = true
    · have hcost : C y = C x-w i.val := by
        calc
          C y = ∑ k, ((if x k then w k else 0)-(if k = i.val then w i.val else 0)) := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : k = i.val
            · subst k; simp [y,mask,hj,hxi i]
            · simp [y,mask,hj,mutateWithMask_single_other x i.val k hk,hk]
          _ = C x-w i.val := by rw [Finset.sum_sub_distrib]; simp [C]
      linarith only [hcost,(hw (σ i)).le]
    · have hp (k : Fin m) :
          (if y k then w k else 0)+(if k = i.val then w i.val else 0) =
            (if x k then w k else 0)+(if k = σ i then w (σ i) else 0) := by
        by_cases hki : k = i.val
        · subst k; simp [y,mask,hj,mutateWithMask,hxi i,hij i]
        · by_cases hkj : k = σ i
          · subst k; simp [y,mask,hj,mutateWithMask,(hij i).symm]
          · simp [y,mask,hj,mutateWithMask,hki,hkj]
      have hcost : C y+w i.val = C x+w (σ i) := by
        have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun k _ => hp k)
        simpa [C,Finset.sum_add_distrib] using h
      linarith only [hcost]
  let masks : E ⊕ I → MutationMask m := Sum.elim (fun i => {i.val}) mask
  let removed : E ⊕ I → Fin m := Sum.elim Subtype.val Subtype.val
  have hfilter (a : E ⊕ I) : (masks a).filter (fun k => x k = true) = {removed a} := by
    cases a with
    | inl e => simp [masks,removed,e.property.1]
    | inr i =>
      by_cases hj : x (σ i) = true
      · simp [masks,mask,removed,hj,hxi i]
      · simp only [masks,Sum.elim_inr,mask,if_neg hj,removed]
        ext k
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hk | hk,hxk⟩
          · exact hk
          · subst k; exact False.elim (hj hxk)
        · intro hk
          subst k
          exact ⟨Or.inl rfl,hxi i⟩
  have hremoved : Function.Injective removed := by
    intro a b hab
    cases a with
    | inl e =>
      cases b with
      | inl f => exact congrArg Sum.inl (Subtype.ext hab)
      | inr i =>
        have hh := e.property.2
        change e.val = i.val at hab
        rw [hab,i.property.1] at hh
        contradiction
    | inr i =>
      cases b with
      | inl e =>
        have hh := e.property.2
        change i.val = e.val at hab
        rw [← hab,i.property.1] at hh
        contradiction
      | inr j => exact congrArg Sum.inr (Subtype.ext hab)
  have hinj : Function.Injective masks := by
    intro a b hab
    apply hremoved
    have hh := congrArg (fun M : MutationMask m => M.filter (fun k => x k = true)) hab
    rw [hfilter a,hfilter b] at hh
    exact Finset.singleton_injective hh
  let S := (Finset.univ : Finset (E ⊕ I)).image masks
  refine ⟨S,?_,?_⟩
  · intro M hM
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hM
    cases a with
    | inl e =>
      refine ⟨Or.inl (by simp [masks]),?_⟩
      change (edgeSubsetGraph ends (mutateWithMask x {e.val})).Connected
      rw [← (hextra e.val e.property.1 e.property.2).1]
      exact (hextra e.val e.property.1 e.property.2).2.1
    | inr i =>
      refine ⟨?_,hchild i⟩
      by_cases hj : x (σ i) = true
      · exact Or.inl (by simp [masks,mask,hj])
      · exact Or.inr (by simp [masks,mask,hj,hij i])
  · change C x-C o ≤ ∑ M ∈ S, gain M
    have he : (∑ e : E, gain {e.val}) = C x-C t := by
      rw [← hextrasum]
      exact (Finset.sum_subtype (Finset.univ.filter (fun j => x j = true ∧ t j = false))
        (fun j => by simp) (fun j => gain {j})).symm
    have hi : C t-C o ≤ ∑ i : I, gain (mask i) :=
      (matched_tree_cost_difference_le t o w (fun j => (hw j).le) σ hσ
        (fun i => (hpairs i).1) (fun i => (hpairs i).2.1)).trans
          (Finset.sum_le_sum (fun i _ => hgain i))
    calc
      C x-C o = (C x-C t)+(C t-C o) := by ring
      _ ≤ (∑ e : E, gain {e.val})+∑ i : I, gain (mask i) := by rw [he]; exact add_le_add (le_refl _) hi
      _ = ∑ a : E ⊕ I, gain (masks a) := by rw [Fintype.sum_sum_type]; rfl
      _ = ∑ M ∈ S, gain M := by
        dsimp only [S]
        rw [Finset.sum_image (by intro a _ b _ h; exact hinj h)]

/-- The actual normalized unary-unbiased transition has connected-state cost
drift at least the minimum specified singleton/pair mass times the cost excess.
Both masses are derived from the law,without a rate-ordering or drift oracle. -/
theorem edgeSubset_connected_weight_drift_ge
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (x o : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let δ := min (law.weight {i}) (law.weight {i,j})
    δ*(C x-C o) ≤ C x-expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x := by
  classical
  dsimp only
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let fit := edgeSubsetFitness ends w penalty
  let δ := min (law.weight {i}) (law.weight {i,j})
  let gain := fun M : MutationMask m => C x-C (selectedAfterMask fit x M)
  have hδ : 0 ≤ δ := le_min (law.weight_nonneg _) (law.weight_nonneg _)
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w (fun k => (hw k).le)
      penalty hpenalty x hx M).2
  obtain ⟨S,hS,hcover⟩ :=
    edgeSubset_connected_exists_covering_selected_gains ends hends hnoloop x o hx ho w hw penalty
  have hweight (M : MutationMask m) (hM : M ∈ S) : δ ≤ law.weight M := by
    rcases (hS M hM).1 with h1 | h2
    · have he : law.weight M = law.weight {i} :=
        law.card_invariant (by simpa only [Finset.card_singleton] using h1)
      rw [he]
      exact min_le_left _ _
    · have he : law.weight M = law.weight {i,j} :=
        law.card_invariant (by rw [Finset.card_pair hij]; exact h2)
      rw [he]
      exact min_le_right _ _
  have hsum : δ*(C x-C o) ≤ ∑ M, law.weight M*gain M := by
    calc
      δ*(C x-C o) ≤ δ*∑ M ∈ S, gain M := mul_le_mul_of_nonneg_left hcover hδ
      _ = ∑ M ∈ S, δ*gain M := by rw [Finset.mul_sum]
      _ ≤ ∑ M ∈ S, law.weight M*gain M :=
        Finset.sum_le_sum (fun M hM => mul_le_mul_of_nonneg_right (hweight M hM) (hgain M))
      _ ≤ ∑ M, law.weight M*gain M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun M _ _ => mul_nonneg (law.weight_nonneg M) (hgain M))
  have heq : (∑ M, law.weight M*gain M) = C x-expectedValueAfter (law.transition fit) C x := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit x) C
    change (∑ M, law.weight M*(C x-C (selectedAfterMask fit x M))) =
      C x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*C y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- Construct an intrinsic optimum,identify its zero-gap literal tree target
on connected support,and derive attained scalar thresholds over all connected
genotypes,including cyclic ones. Positive thresholds do not imply treehood. -/
theorem edgeSubset_exists_connected_optimum_target_gaps
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun x : BitString m => ∑ i, if x i then w i else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ x : BitString m, (edgeSubsetGraph ends x).Connected → C o ≤ C x) ∧
      (∀ x : BitString m, (edgeSubsetGraph ends x).Connected →
        (C x-C o ≤ 0 ↔ (edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o)) ∧
      ∀ k : ℝ,
        (∀ x : BitString m, (edgeSubsetGraph ends x).Connected → C x-C o ≤ k) ∨
        ∃ a : ℝ, k < a ∧
          (∃ x : BitString m, (edgeSubsetGraph ends x).Connected ∧ C x-C o = a) ∧
          ∀ x : BitString m, (edgeSubsetGraph ends x).Connected →
            (C x-C o ≤ k ↔ C x-C o < a) := by
  classical
  let C := fun x : BitString m => ∑ i, if x i then w i else 0
  obtain ⟨o,ho,hmin⟩ := edgeSubset_exists_minimum_connected_tree ends w hw hambient
  refine ⟨o,ho,hmin,?_,?_⟩
  · intro x hx
    constructor
    · intro hgap
      have hle : C x ≤ C o := sub_nonpos.mp hgap
      refine ⟨⟨hx,?_⟩,hle⟩
      by_contra hcycle
      obtain ⟨i,_,_,hy,hcost,_⟩ :=
        edgeSubset_cyclic_exists_accepted_singleton_deletion ends w hw 0 x hx hcycle
      have hlow := hmin _ hy
      change C _ = C x-w i at hcost
      linarith only [hle,hlow,hcost,hw i]
    · intro htarget
      exact sub_nonpos.mpr htarget.2
  · intro k
    let S : Finset (BitString m) := Finset.univ.filter
      (fun x => (edgeSubsetGraph ends x).Connected ∧ k < C x-C o)
    by_cases hS : S.Nonempty
    · obtain ⟨z,hz,hzmin⟩ := Finset.exists_min_image S (fun x => C x-C o) hS
      have hzdata : (edgeSubsetGraph ends z).Connected ∧ k < C z-C o :=
        (Finset.mem_filter.mp hz).2
      refine Or.inr ⟨C z-C o,hzdata.2,⟨z,hzdata.1,rfl⟩,?_⟩
      intro x hx
      constructor
      · intro hle
        exact hle.trans_lt hzdata.2
      · intro hlt
        by_contra hn
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,lt_of_not_ge hn⟩
        exact (not_le_of_gt hlt) (hzmin x hxS)
    · refine Or.inl ?_
      intro x hx
      by_contra hn
      apply hS
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,lt_of_not_ge hn⟩⟩

private theorem edgeSubset_transition_non_connected
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m)
    (x y : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hy : ¬ (edgeSubsetGraph ends y).Connected) :
    law.transition (edgeSubsetFitness ends w penalty) x y = 0 := by
  classical
  unfold StaticUnaryUnbiasedMutation.transition finiteRandomTransition pushforwardWeight
  apply Finset.sum_eq_zero
  intro M _
  have hc := (edgeSubset_selected_connected_cost_le ends w (fun i => (hw i).le)
    penalty hpenalty x hx M).1
  have hne : selectedAfterMask (edgeSubsetFitness ends w penalty) x M ≠ y := by
    intro he
    rw [he] at hc
    exact hy hc
  simp [hne]

private theorem edgeSubset_finiteHorizon_congr_on_support
    {m : ℕ} (fitness : BitString m → ℝ) (law : StaticUnaryUnbiasedMutation m)
    (D : BitString m → Prop)
    (hstep : ∀ z, D z → ∀ M, D (selectedAfterMask fitness z M))
    (s t : Set (BitString m))
    [DecidablePred (fun z => z ∈ s)] [DecidablePred (fun z => z ∈ t)]
    (hagree : ∀ z, D z → (z ∈ s ↔ z ∈ t))
    (N : ℕ) (x : BitString m) (hx : D x) :
    finiteHorizonRuntime (law.transition fitness) s N x =
      finiteHorizonRuntime (law.transition fitness) t N x := by
  classical
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    by_cases hs : x ∈ s
    · have ht : x ∈ t := (hagree x hx).mp hs
      rw [finiteHorizonRuntime_succ_of_mem _ s N x hs,
        finiteHorizonRuntime_succ_of_mem _ t N x ht]
    · have ht : x ∉ t := fun h => hs ((hagree x hx).mpr h)
      rw [finiteHorizonRuntime_succ_of_not_mem _ s N x hs,
        finiteHorizonRuntime_succ_of_not_mem _ t N x ht]
      congr 1
      unfold expectedValueAfter
      change (∑ y, pushforwardWeight law.weight (selectedAfterMask fitness x) y*
        finiteHorizonRuntime (law.transition fitness) s N y) =
        ∑ y, pushforwardWeight law.weight (selectedAfterMask fitness x) y*
          finiteHorizonRuntime (law.transition fitness) t N y
      rw [pushforwardWeight_expectation,pushforwardWeight_expectation]
      apply Finset.sum_congr rfl
      intro M _
      rw [ih _ (hstep x hx M)]

private theorem edgeSubset_finiteHorizon_congr_on_connected
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m)
    (s t : Set (BitString m))
    [DecidablePred (fun z => z ∈ s)] [DecidablePred (fun z => z ∈ t)]
    (hagree : ∀ z, (edgeSubsetGraph ends z).Connected → (z ∈ s ↔ z ∈ t))
    (N : ℕ) (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
    finiteHorizonRuntime (law.transition (edgeSubsetFitness ends w penalty)) s N x =
      finiteHorizonRuntime (law.transition (edgeSubsetFitness ends w penalty)) t N x := by
  classical
  exact edgeSubset_finiteHorizon_congr_on_support (edgeSubsetFitness ends w penalty) law
    (fun z => (edgeSubsetGraph ends z).Connected)
    (fun z hz M => (edgeSubset_selected_connected_cost_le ends w (fun i => (hw i).le)
      penalty hpenalty z hz M).1) s t hagree N x hx

/-- Actual positive-singleton/pair-law selected runtime to an intrinsic optimum
tree from any connected start. The optimum and positive attained gap are
constructed;no drift,gap or optimizer certificate is supplied. -/
theorem edgeSubset_exists_connected_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let δ := min (law.weight {i}) (law.weight {i,j})
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ((∀ x, (edgeSubsetGraph ends x).Connected →
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x = 0) ∨
        ∃ a : ℝ, 0 < a ∧
          (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C o = a) ∧
          ∀ x, (edgeSubsetGraph ends x).Connected →
            runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
              ENNReal.ofReal (if C x-C o ≤ 0 then 0 else
                δ⁻¹*(1+Real.log ((C x-C o)/a)))) := by
  classical
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let δ := min (law.weight {i}) (law.weight {i,j})
  obtain ⟨o,ho,hopt,hzero,hthresholds⟩ :=
    edgeSubset_exists_connected_optimum_target_gaps ends w hw hambient
  refine ⟨o,ho,hopt,?_⟩
  rcases hthresholds 0 with hall | ⟨a,ha,hatt,hsep⟩
  · refine Or.inl ?_
    intro x hx
    have hxmem : x ∈ {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} :=
      (hzero x hx).mp (hall x hx)
    have hN : ∀ N, finiteHorizonRuntime P
        {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} N x = 0 := by
      intro N
      cases N with
      | zero => rfl
      | succ N => exact finiteHorizonRuntime_succ_of_mem _ _ N x hxmem
    change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x = 0
    unfold runtimeSup
    simp only [hN,ENNReal.ofReal_zero,iSup_const]
  · refine Or.inr ⟨a,ha,hatt,?_⟩
    let G := fun z : BitString m => C z-C o
    let W := fun z : BitString m => if (edgeSubsetGraph ends z).Connected then G z else 0
    have hP : IsStochastic P := StaticUnaryUnbiasedMutation.transition_stochastic _ _
    have hδ : 0 < δ := lt_min hsingle hpair
    have hW (z : BitString m) : 0 ≤ W z := by
      by_cases hz : (edgeSubsetGraph ends z).Connected
      · rw [show W z = G z from if_pos hz]
        exact sub_nonneg.mpr (hopt z hz)
      · rw [show W z = 0 from if_neg hz]
    have hconnected (z : BitString m) (hne : W z ≠ 0) :
        (edgeSubsetGraph ends z).Connected := by
      by_contra hz
      exact hne (if_neg hz)
    have hminimum : ∀ z, z ∉ realPotentialTarget W → a ≤ W z := by
      intro z hz
      change W z ≠ 0 at hz
      have hc := hconnected z hz
      have hG0 : ¬ G z ≤ 0 := by
        intro hle
        have he : G z = 0 := le_antisymm hle (sub_nonneg.mpr (hopt z hc))
        exact hz (by rw [show W z = G z from if_pos hc,he])
      have hna : ¬ G z < a := fun h => hG0 ((hsep z hc).mpr h)
      rw [show W z = G z from if_pos hc]
      exact not_lt.mp hna
    have hmult : HasMultiplicativeDriftLowerBound P W δ := by
      intro z hp
      have hc := hconnected z (ne_of_gt hp)
      have he : expectedValueAfter P W z = expectedValueAfter P G z := by
        unfold expectedValueAfter
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : (edgeSubsetGraph ends y).Connected
        · rw [show W y = G y from if_pos hy]
        · have hp0 : P z y = 0 :=
            edgeSubset_transition_non_connected ends w hw penalty hpenalty law z y hc hy
          rw [hp0]
          simp
      have hshift : expectedValueAfter P G z = expectedValueAfter P C z-C o := by
        unfold expectedValueAfter
        simp_rw [G,mul_sub]
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,hP.2 z,one_mul]
      have hd := edgeSubset_connected_weight_drift_ge ends hends hnoloop z o hc ho.connected
        w hw penalty hpenalty law i j hij
      change δ*G z ≤ C z-expectedValueAfter P C z at hd
      have hg : C z-expectedValueAfter P C z = G z-expectedValueAfter P W z := by
        rw [he,hshift]
        dsimp only [G]
        ring
      rw [hg] at hd
      change δ*W z ≤ W z-expectedValueAfter P W z
      rw [show W z = G z from if_pos hc]
      exact hd
    have hagree (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
        z ∈ realPotentialTarget W ↔ z ∈ {y | (edgeSubsetGraph ends y).IsTree ∧ C y ≤ C o} := by
      change W z = 0 ↔ (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o
      rw [show W z = G z from if_pos hz]
      have he : G z = 0 ↔ G z ≤ 0 :=
        ⟨fun h => h.le,fun h => le_antisymm h (sub_nonneg.mpr (hopt z hz))⟩
      exact he.trans (hzero z hz)
    intro x hx
    have hcongr : runtimeSup P (realPotentialTarget W) x =
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x := by
      unfold runtimeSup
      congr 1
      funext N
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected
        ends w hw penalty hpenalty law _ _ hagree N x hx)
    have hbound := multiplicativeDrift_runtimeSup_le P W δ a hP hδ ha hW hminimum hmult x
    have hwx : W x = G x := if_pos hx
    have hcertificate : multiplicativeDriftRuntime δ a W x =
        if G x ≤ 0 then 0 else δ⁻¹*(1+Real.log (G x/a)) := by
      by_cases hg : G x ≤ 0
      · have hG0 : G x = 0 := le_antisymm hg (sub_nonneg.mpr (hopt x hx))
        simp [multiplicativeDriftRuntime,additiveDriftRuntime,
          multiplicativeDriftPotential,hwx,hG0]
      · have hne : W x ≠ 0 := by rw [hwx]; exact ne_of_gt (lt_of_not_ge hg)
        rw [if_neg hg,multiplicativeDriftRuntime_eq_log_ratio W δ a (ne_of_gt ha) x hne,hwx]
    rw [hcongr,hcertificate] at hbound
    exact hbound

/-- The unchanged independent-bit mutation algorithm has the connected-start
exact-optimum runtime bound,with positivity and exact singleton/pair masses
proved from its parameter. The coefficient uses their minimum,not an assumed
ordering. This is a selected-state iteration bound. -/
theorem edgeSubset_independent_exists_connected_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let δ := min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ((∀ x, (edgeSubsetGraph ends x).Connected →
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x = 0) ∨
        ∃ a : ℝ, 0 < a ∧
          (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C o = a) ∧
          ∀ x, (edgeSubsetGraph ends x).Connected →
            runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
              ENNReal.ofReal (if C x-C o ≤ 0 then 0 else
                δ⁻¹*(1+Real.log ((C x-C o)/a)))) := by
  classical
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i,j] at hv
  have hmass (M : MutationMask m) : 0 < law.weight M := by
    change 0 < p^M.card*(1-p)^(m-M.card)
    exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hδ : min (law.weight {i}) (law.weight {i,j}) =
      min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2)) := by
    change min (p^({i} : MutationMask m).card*(1-p)^(m-({i} : MutationMask m).card))
      (p^({i,j} : MutationMask m).card*(1-p)^(m-({i,j} : MutationMask m).card)) = _
    simp only [Finset.card_singleton,Finset.card_pair hij,pow_one]
  have h := edgeSubset_exists_connected_runtime_bound ends hends hnoloop w hw
    penalty hpenalty law i j hij (hmass _) (hmass _) hambient
  simpa only [hδ] using h

/-- The original normalized mask law updates the selected parent and the last
evaluated raw query,including rejected offspring. Initialize at `(x,x)`. -/
noncomputable def edgeSubset_queryTransition
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) :
    TransitionMatrix (BitString m × BitString m) :=
  finiteRandomTransition (fun _ M => law.weight M)
    (fun a M =>
      (selectedAfterMask (edgeSubsetFitness ends w penalty) a.1 M,mutateWithMask a.1 M))

/-- The actual general-law parent/query kernel is stochastic. -/
theorem edgeSubset_queryTransition_stochastic
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) :
    IsStochastic (edgeSubset_queryTransition ends w penalty law) := by
  unfold edgeSubset_queryTransition
  apply finiteRandomTransition_stochastic
  · intro a M
    exact law.weight_nonneg M
  · intro a
    exact law.weight_sum

private theorem edgeSubset_selected_optimum_query_iff
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (o : BitString m)
    (hopt : ∀ z, (edgeSubsetGraph ends z).Connected →
      (∑ i, if o i then w i else 0) ≤ ∑ i, if z i then w i else 0)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hbad : ¬ ((edgeSubsetGraph ends x).IsTree ∧
      (∑ i, if x i then w i else 0) ≤ ∑ i, if o i then w i else 0))
    (M : MutationMask m) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    ((edgeSubsetGraph ends (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)).IsTree ∧
      C (selectedAfterMask (edgeSubsetFitness ends w penalty) x M) ≤ C o) ↔
      ((edgeSubsetGraph ends (mutateWithMask x M)).IsTree ∧ C (mutateWithMask x M) ≤ C o) := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let y := mutateWithMask x M
  change ¬ ((edgeSubsetGraph ends x).IsTree ∧ C x ≤ C o) at hbad
  change ((edgeSubsetGraph ends (selectedAfterMask fit x M)).IsTree ∧
    C (selectedAfterMask fit x M) ≤ C o) ↔ ((edgeSubsetGraph ends y).IsTree ∧ C y ≤ C o)
  by_cases ha : Accepts fit x y
  · rw [show selectedAfterMask fit x M = y from elitistSelect_of_accepts _ x y ha]
  · rw [show selectedAfterMask fit x M = x from elitistSelect_of_rejects _ x y ha]
    constructor
    · intro h
      exact False.elim (hbad h)
    · intro hr
      have hcard (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
          Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
        letI := hz.nonempty
        exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
      have hc : C y ≤ C x := hr.2.trans (hopt x hx)
      have hfit : Accepts fit x y := by
        change -(penalty*(Nat.card (edgeSubsetGraph ends x).ConnectedComponent : ℝ)+C x) ≤
          -(penalty*(Nat.card (edgeSubsetGraph ends y).ConnectedComponent : ℝ)+C y)
        rw [hcard x hx,hcard y hr.1.connected]
        simp only [Nat.cast_one,mul_one]
        linarith only [hc]
      exact False.elim (ha hfit)

private theorem edgeSubset_optimum_joint_finiteHorizon_eq
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (o : BitString m)
    (hopt : ∀ z, (edgeSubsetGraph ends z).Connected →
      (∑ i, if o i then w i else 0) ≤ ∑ i, if z i then w i else 0)
    (N : ℕ) (a : BitString m × BitString m)
    (ha : (edgeSubsetGraph ends a.1).Connected)
    (hrel : ((edgeSubsetGraph ends a.1).IsTree ∧
        (∑ i, if a.1 i then w i else 0) ≤ ∑ i, if o i then w i else 0) ↔
      ((edgeSubsetGraph ends a.2).IsTree ∧
        (∑ i, if a.2 i then w i else 0) ≤ ∑ i, if o i then w i else 0)) :
    finiteHorizonRuntime (edgeSubset_queryTransition ends w penalty law)
      {b | (edgeSubsetGraph ends b.2).IsTree ∧
        (∑ i, if b.2 i then w i else 0) ≤ ∑ i, if o i then w i else 0} N a =
    finiteHorizonRuntime (law.transition (edgeSubsetFitness ends w penalty))
      {z | (edgeSubsetGraph ends z).IsTree ∧
        (∑ i, if z i then w i else 0) ≤ ∑ i, if o i then w i else 0} N a.1 := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let step : (BitString m × BitString m) → MutationMask m → BitString m × BitString m :=
    fun a M => (selectedAfterMask fit a.1 M,mutateWithMask a.1 M)
  let J := edgeSubset_queryTransition ends w penalty law
  let P := law.transition fit
  let Q : Set (BitString m × BitString m) :=
    {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o}
  let S : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o}
  change a.1 ∈ S ↔ a ∈ Q at hrel
  change finiteHorizonRuntime J Q N a = finiteHorizonRuntime P S N a.1
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    by_cases hs : a.1 ∈ S
    · have hq : a ∈ Q := hrel.mp hs
      rw [finiteHorizonRuntime_succ_of_mem J Q N a hq,
        finiteHorizonRuntime_succ_of_mem P S N a.1 hs]
    · have hq : a ∉ Q := fun h => hs (hrel.mpr h)
      rw [finiteHorizonRuntime_succ_of_not_mem J Q N a hq,
        finiteHorizonRuntime_succ_of_not_mem P S N a.1 hs]
      congr 1
      unfold expectedValueAfter
      change (∑ b, pushforwardWeight law.weight (step a) b*finiteHorizonRuntime J Q N b) =
        ∑ z, pushforwardWeight law.weight (selectedAfterMask fit a.1) z*finiteHorizonRuntime P S N z
      rw [pushforwardWeight_expectation,pushforwardWeight_expectation]
      apply Finset.sum_congr rfl
      intro M _
      have hc : (edgeSubsetGraph ends (step a M).1).Connected :=
        (edgeSubset_selected_connected_cost_le ends w (fun i => (hw i).le)
          penalty hpenalty a.1 ha M).1
      have hr : (step a M).1 ∈ S ↔ step a M ∈ Q :=
        edgeSubset_selected_optimum_query_iff ends w penalty o hopt a.1 ha hs M
      exact congrArg (fun r : ℝ => law.weight M*r) (ih (step a M) hc hr)

private theorem edgeSubset_optimum_query_clock
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (o : BitString m)
    (hopt : ∀ z, (edgeSubsetGraph ends z).Connected →
      (∑ i, if o i then w i else 0) ≤ ∑ i, if z i then w i else 0)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let S : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o}
    let Q : Set (BitString m × BitString m) :=
      {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o}
    runtimeSup (edgeSubset_queryTransition ends w penalty law) Q (x,x) =
        runtimeSup (law.transition (edgeSubsetFitness ends w penalty)) S x ∧
      (∫⁻ path : ℕ → (BitString m × BitString m),
        transitionTrajectoryFirstHittingTime Q (x,x) path + 1
        ∂transitionTrajectoryMeasure (edgeSubset_queryTransition ends w penalty law)
          (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) =
        runtimeSup (law.transition (edgeSubsetFitness ends w penalty)) S x + 1 := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let J := edgeSubset_queryTransition ends w penalty law
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let S : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o}
  let Q : Set (BitString m × BitString m) :=
    {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o}
  have heq : runtimeSup J Q (x,x) = runtimeSup P S x := by
    unfold runtimeSup
    congr 1
    funext N
    exact congrArg ENNReal.ofReal (edgeSubset_optimum_joint_finiteHorizon_eq
      ends w hw penalty hpenalty law o hopt N (x,x) hx Iff.rfl)
  refine ⟨heq,?_⟩
  rw [MeasureTheory.lintegral_add_right _ measurable_const]
  rw [transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup]
  rw [heq]
  simp
  exact @runtimeSup_congr_target _ _ P S _ _ _ rfl x

/-- An intrinsic minimum tree has the actual raw-query/selected clock equality
and physical evaluation mean including initialization,from every connected
start. No positive mutation rate or finite-runtime assumption is needed. -/
theorem edgeSubset_exists_optimum_query_clock
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ x : BitString m, (edgeSubsetGraph ends x).Connected →
        runtimeSup (edgeSubset_queryTransition ends w penalty law)
          {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o} (x,x) =
          runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
            {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ∧
        (∫⁻ path : ℕ → (BitString m × BitString m),
          transitionTrajectoryFirstHittingTime
            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o} (x,x) path + 1
          ∂transitionTrajectoryMeasure (edgeSubset_queryTransition ends w penalty law)
            (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) =
          runtimeSup (law.transition (edgeSubsetFitness ends w penalty))
            {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x + 1 := by
  classical
  obtain ⟨o,ho,hopt⟩ := edgeSubset_exists_minimum_connected_tree ends w hw hambient
  exact ⟨o,ho,hopt,fun x hx => edgeSubset_optimum_query_clock
    ends w hw penalty hpenalty law o hopt x hx⟩

/-- The unchanged independent-bit algorithm has actual optimum-tree raw-query
and physical-evaluation upper bounds. The optimizer and attained gap are
constructed internally;initialization contributes exactly one evaluation. -/
theorem edgeSubset_independent_exists_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
    let J := edgeSubset_queryTransition ends w penalty law
    let δ := min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ((∀ x, (edgeSubsetGraph ends x).Connected →
          runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) = 0 ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) = 1) ∨
        ∃ a : ℝ, 0 < a ∧
          (∃ z, (edgeSubsetGraph ends z).Connected ∧ C z-C o = a) ∧
          ∀ x, (edgeSubsetGraph ends x).Connected →
            runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) ≤
              ENNReal.ofReal (if C x-C o ≤ 0 then 0 else δ⁻¹*(1+Real.log ((C x-C o)/a))) ∧
            (∫⁻ path : ℕ → (BitString m × BitString m),
              transitionTrajectoryFirstHittingTime
                {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
              ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
              ENNReal.ofReal (if C x-C o ≤ 0 then 0 else δ⁻¹*(1+Real.log ((C x-C o)/a)))+1) := by
  classical
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  obtain ⟨o,ho,hopt,hbounds⟩ := edgeSubset_independent_exists_connected_runtime_bound
    ends hends hnoloop w hw penalty hpenalty hm p hp0 hp1 hambient
  refine ⟨o,ho,hopt,?_⟩
  rcases hbounds with hall | ⟨a,ha,hatt,hupper⟩
  · refine Or.inl ?_
    intro x hx
    have hc := edgeSubset_optimum_query_clock ends w hw penalty hpenalty law o hopt x hx
    refine ⟨hc.1.trans (hall x hx),?_⟩
    rw [hc.2,hall x hx,zero_add]
  · refine Or.inr ⟨a,ha,hatt,?_⟩
    intro x hx
    have hc := edgeSubset_optimum_query_clock ends w hw penalty hpenalty law o hopt x hx
    have hs := hupper x hx
    refine ⟨hc.1.le.trans hs,?_⟩
    rw [hc.2]
    exact add_le_add hs (le_refl (1 : ENNReal))

private theorem independent_singleton_pair_min {m : ℕ} (hm : 2 ≤ m)
    (p : ℝ) (hp0 : 0 ≤ p) (hhalf : p ≤ 1/2) :
    min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2)) = p^2*(1-p)^(m-2) := by
  have hbase : 0 ≤ 1-p := sub_nonneg.mpr (hhalf.trans (by norm_num))
  have hpcomp : p ≤ 1-p := by linarith only [hhalf]
  have hsq : p^2 ≤ p*(1-p) := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hpcomp hp0
  apply min_eq_right
  calc
    p^2*(1-p)^(m-2) ≤ (p*(1-p))*(1-p)^(m-2) :=
      mul_le_mul_of_nonneg_right hsq (pow_nonneg hbase _)
    _ = p*(1-p)^(m-1) := by
      rw [show m-1 = (m-2)+1 by omega,pow_succ]
      ring

/-- The unchanged independent-bit algorithm at standard rate `1/m` has the
integer-weight optimum-query display with a constructed optimum and attained
maximum. Initial states are trees;physical evaluations include initialization. -/
theorem edgeSubset_independent_integer_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
        let R := fun x : BitString m => if C x-C o ≤ 0 then 0 else
          ((m : ℝ)^2/(1-1/(m : ℝ))^(m-2))*(1+Real.log B)
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) ≤
            ENNReal.ofReal (R x) ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal (R x)+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  let J := edgeSubset_queryTransition ends w penalty law
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,hbounds⟩ := edgeSubset_independent_exists_query_runtime_bound
    ends hends hnoloop w hwR penalty hpenalty hm p hp0 hp1 hambient
  obtain ⟨wmax,hmaximum,hmax,henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun i => (hwR i).le) (by omega)
  let B : ℝ := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let G := fun z : BitString m => C z-C o
  let coeff : ℝ := (m : ℝ)^2/(1-p)^(m-2)
  let R := fun x : BitString m => if G x ≤ 0 then 0 else coeff*(1+Real.log B)
  have hcoeff : 0 ≤ coeff :=
    div_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have hrate : (min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2)))⁻¹ = coeff := by
    rw [independent_singleton_pair_min hm p hp0.le hhalf]
    dsimp only [p,coeff]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  refine ⟨o,ho,hopt,wmax,hmaximum,hmax,?_⟩
  dsimp only
  intro x hx
  rcases hbounds with hall | ⟨a,ha,hatt,hupper⟩
  · obtain ⟨hindex,heval⟩ := hall x hx.connected
    change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) = 0 at hindex
    change (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime
        {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) = 1 at heval
    refine ⟨?_,?_⟩
    · rw [hindex]
      exact bot_le
    · rw [heval]
      simpa only [zero_add] using
        (add_le_add (show (0 : ENNReal) ≤ ENNReal.ofReal (R x) from bot_le)
          (le_refl (1 : ENNReal)))
  · have ha1 : (1 : ℝ) ≤ a := by
      obtain ⟨z,_hz,hza⟩ := hatt
      change C z-C o = a at hza
      have hgap : (0 : ℝ) < C z-C o := by rw [hza]; exact ha
      have h := integer_edgeCost_gap_ge_succ W z o 0 (by simpa using hgap)
      have hh : (1 : ℝ) ≤ C z-C o := by
        simpa only [Nat.cast_zero,zero_add] using h
      rw [hza] at hh
      exact hh
    obtain ⟨hindex,heval⟩ := hupper x hx.connected
    have hform :
        (if G x ≤ 0 then 0 else
          (min (p*(1-p)^(m-1)) (p^2*(1-p)^(m-2)))⁻¹*(1+Real.log (G x/a))) ≤ R x := by
      rw [hrate]
      by_cases hg : G x ≤ 0
      · simp [R,hg]
      · have hG : 0 < G x := lt_of_not_ge hg
        have hGB : G x ≤ B := henvelope x hx o
        have hratio : G x/a ≤ B := (div_le_self hG.le ha1).trans hGB
        have hlog := Real.log_le_log (div_pos hG ha) hratio
        simp only [R,if_neg hg]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hlog) hcoeff
    refine ⟨hindex.trans (ENNReal.ofReal_le_ofReal hform),?_⟩
    exact heval.trans (add_le_add (ENNReal.ofReal_le_ofReal hform) (le_refl (1 : ENNReal)))


private theorem harmonic_scaled_drop {j n : ℕ} (hj : j ≤ n) :
    (n : ℝ)-(j : ℝ) ≤ (n : ℝ)*(harmonicReal n-harmonicReal j) := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      simp
    · have hjn : j ≤ n := by omega
      have hi := ih hjn
      have hH : 0 ≤ harmonicReal n-harmonicReal j :=
        sub_nonneg.mpr (harmonicReal_mono hjn)
      have hsucc : harmonicReal (n+1) = harmonicReal n+((n : ℝ)+1)⁻¹ := by
        simp [harmonicReal,harmonic_succ]
      have hinv : ((n : ℝ)+1)*((n : ℝ)+1)⁻¹ = 1 := by
        apply mul_inv_cancel₀
        positivity
      rw [hsucc,Nat.cast_add,Nat.cast_one]
      nlinarith

private theorem edgeSubset_exists_integer_harmonic_on_support
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (D : BitString m → Prop)
    (hDconn : ∀ z, D z → (edgeSubsetGraph ends z).Connected)
    (hDstep : ∀ z, D z → ∀ M,
      D (selectedAfterMask (edgeSubsetFitness ends (fun k => (W k : ℝ)) penalty) z M))
    (δ : ℝ) (hδ : 0 < δ)
    (hDdrift : ∀ z o : BitString m, D z → (edgeSubsetGraph ends o).IsTree →
      δ*((∑ k, if z k then (W k : ℝ) else 0)-(∑ k, if o k then (W k : ℝ) else 0)) ≤
        (∑ k, if z k then (W k : ℝ) else 0)-
          expectedValueAfter (law.transition (edgeSubsetFitness ends (fun k => (W k : ℝ)) penalty))
            (fun y => ∑ k, if y k then (W k : ℝ) else 0) z)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let I := fun z : BitString m => ∑ k, if z k then W k else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ x, D x → runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
        ENNReal.ofReal (δ⁻¹*harmonicReal (I x-I o).toNat) := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let I := fun z : BitString m => ∑ k, if z k then W k else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  have hP : IsStochastic P := law.transition_stochastic fit
  have hcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : z k = true <;> simp [hz]
  obtain ⟨o,ho,hopt,hzero,_hthresholds⟩ :=
    edgeSubset_exists_connected_optimum_target_gaps ends w hwR hambient
  let N := fun z : BitString m =>
    if D z then (I z-I o).toNat else 0
  let H := fun z => harmonicReal (N z)
  let T : Set (BitString m) := {z | N z = 0}
  have hNcast (z : BitString m) (hz : D z) :
      (N z : ℝ) = C z-C o := by
    have hI : 0 ≤ I z-I o := by
      have hR : (0 : ℝ) ≤ ((I z-I o : ℤ) : ℝ) := by
        rw [Int.cast_sub,hcast z,hcast o]
        exact sub_nonneg.mpr (hopt z (hDconn z hz))
      exact_mod_cast hR
    have he : ((I z-I o).toNat : ℤ) = I z-I o := Int.toNat_of_nonneg hI
    rw [show N z = (I z-I o).toNat from if_pos hz]
    have hr := congrArg (fun t : ℤ => (t : ℝ)) he
    simpa only [Int.cast_natCast,Int.cast_sub,hcast] using hr
  have hdrop (F : BitString m → ℝ) (z : BitString m) :
      (∑ M, law.weight M*(F z-F (selectedAfterMask fit z M))) = driftAt P F z := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit z) F
    change (∑ M, law.weight M*(F z-F (selectedAfterMask fit z M))) =
      F z-∑ y, pushforwardWeight law.weight (selectedAfterMask fit z) y*F y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hHnonneg (z : BitString m) : 0 ≤ H z := harmonicReal_nonneg _
  have hHzero (z : BitString m) (hz : z ∈ T) : H z = 0 := by
    change N z = 0 at hz
    simp [H,hz]
  have hdrift (z : BitString m) (hz : z ∉ T) : δ ≤ driftAt P H z := by
    have hNne : N z ≠ 0 := hz
    have hzD : D z := by
      by_contra h
      exact hNne (if_neg h)
    have hc := hDconn z hzD
    have hNpos : (0 : ℝ) < N z := by exact_mod_cast (Nat.pos_of_ne_zero hNne)
    have hpoint (M : MutationMask m) :
        C z-C (selectedAfterMask fit z M) ≤
          (N z : ℝ)*(H z-H (selectedAfterMask fit z M)) := by
      let y := selectedAfterMask fit z M
      have hy := edgeSubset_selected_connected_cost_le ends w (fun k => (hwR k).le)
        penalty hpenalty z hc M
      have hle : N y ≤ N z := by
        have hR : (N y : ℝ) ≤ N z := by
          rw [hNcast y (hDstep z hzD M),hNcast z hzD]
          exact sub_le_sub_right hy.2 _
        exact_mod_cast hR
      have h := harmonic_scaled_drop hle
      rw [hNcast z hzD,hNcast y (hDstep z hzD M)] at h
      dsimp only [H]
      change C z-C y ≤ (N z : ℝ)*(harmonicReal (N z)-harmonicReal (N y))
      rw [hNcast z hzD]
      linarith only [h]
    have hd := hDdrift z o hzD ho
    change δ*(C z-C o) ≤ driftAt P C z at hd
    have hscaled : δ*(N z : ℝ) ≤ (N z : ℝ)*driftAt P H z := by
      calc
        δ*(N z : ℝ) = δ*(C z-C o) := by rw [hNcast z hzD]
        _ ≤ driftAt P C z := hd
        _ = ∑ M, law.weight M*(C z-C (selectedAfterMask fit z M)) := (hdrop C z).symm
        _ ≤ ∑ M, law.weight M*((N z : ℝ)*(H z-H (selectedAfterMask fit z M))) :=
          Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
        _ = (N z : ℝ)*∑ M, law.weight M*(H z-H (selectedAfterMask fit z M)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro M _
          ring
        _ = (N z : ℝ)*driftAt P H z := by rw [hdrop H z]
    rw [mul_comm δ] at hscaled
    exact le_of_mul_le_mul_left hscaled hNpos
  have hagree (z : BitString m) (hz : D z) :
      z ∈ T ↔ z ∈ {y | (edgeSubsetGraph ends y).IsTree ∧ C y ≤ C o} := by
    have he : N z = 0 ↔ C z-C o ≤ 0 := by
      constructor
      · intro hn
        have h := hNcast z hz
        rw [hn,Nat.cast_zero] at h
        linarith
      · intro hle
        have heq : C z-C o = 0 := le_antisymm hle (sub_nonneg.mpr (hopt z (hDconn z hz)))
        have h := hNcast z hz
        rw [heq] at h
        exact_mod_cast h
    exact he.trans (hzero z (hDconn z hz))
  refine ⟨o,ho,hopt,?_⟩
  intro x hx
  have hb := additiveDrift_runtimeSup_le P T H δ hP hδ hHnonneg hHzero hdrift x
  have hcongr : runtimeSup P T x =
      runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x := by
    unfold runtimeSup
    congr 1
    funext L
    exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_support
      fit law D hDstep _ _ hagree L x hx)
  rw [hcongr] at hb
  simpa only [additiveDriftRuntime,H,N,if_pos hx] using hb

private theorem edgeSubset_exists_integer_harmonic_runtime
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let I := fun z : BitString m => ∑ k, if z k then W k else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let δ := min (law.weight {i}) (law.weight {i,j})
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ x, (edgeSubsetGraph ends x).Connected →
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
          ENNReal.ofReal (δ⁻¹*harmonicReal (I x-I o).toNat) := by
  classical
  have hwR : ∀ k, (0 : ℝ) < (W k : ℝ) := by intro k; exact_mod_cast hw k
  exact edgeSubset_exists_integer_harmonic_on_support ends W hw penalty hpenalty law
    (fun z => (edgeSubsetGraph ends z).Connected) (fun _ h => h)
    (fun z hz M => (edgeSubset_selected_connected_cost_le ends (fun k => (W k : ℝ))
      (fun k => (hwR k).le) penalty hpenalty z hz M).1)
    (min (law.weight {i}) (law.weight {i,j})) (lt_min hsingle hpair)
    (fun z o hz ho => edgeSubset_connected_weight_drift_ge ends hends hnoloop z o hz ho.connected
      (fun k => (W k : ℝ)) hwR penalty hpenalty law i j hij) hambient

private theorem edgeSubset_integer_tree_cost_one_le
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i) (i : Fin m)
    (o : BitString m) (ho : (edgeSubsetGraph ends o).IsTree) :
    (1 : ℝ) ≤ ∑ k, if o k then (W k : ℝ) else 0 := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  letI : Nontrivial V := ⟨⟨(ends i).1,(ends i).2,hnoloop i⟩⟩
  have hv : 1 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp ho).2
  rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop o] at hc
  have hn : 1 ≤ oneCount o := by omega
  have hcount : (1 : ℝ) ≤ oneCount o := by exact_mod_cast hn
  have hWone (k : Fin m) : (1 : ℝ) ≤ w k := by
    have h : (1 : ℤ) ≤ W k := by have := hw k; omega
    change (1 : ℝ) ≤ (W k : ℝ)
    exact_mod_cast h
  have hcost : (oneCount o : ℝ) ≤ C o := by
    dsimp only [oneCount,C]
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : o k = true <;> simp [bitValue,hk,hWone k]
  exact hcount.trans hcost

/-- The actual standard independent-bit algorithm has the uniform integer-weight
optimum-tree physical evaluation bound,including initialization. The harmonic
selected-gap proof absorbs that evaluation;no counting convention is assumed. -/
theorem edgeSubset_independent_integer_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        let K := ((m : ℝ)^2/(1-1/(m : ℝ))^(m-2))*
          (1+Real.log (((Nat.card V-1 : ℕ) : ℝ)*wmax))
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) ≤
            ENNReal.ofReal K ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal K := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let I := fun z : BitString m => ∑ k, if z k then W k else 0
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hmR)
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let J := edgeSubset_queryTransition ends w penalty law
  let δ := p^2*(1-p)^(m-2)
  let coeff : ℝ := (m : ℝ)^2/(1-p)^(m-2)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hval := congrArg Fin.val h; norm_num [i,j] at hval
  have hmass (M : MutationMask m) : 0 < law.weight M := by
    change 0 < p^M.card*(1-p)^(m-M.card)
    exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hrate : min (law.weight {i}) (law.weight {i,j}) = δ := by
    change min (p^({i} : MutationMask m).card*(1-p)^(m-({i} : MutationMask m).card))
      (p^({i,j} : MutationMask m).card*(1-p)^(m-({i,j} : MutationMask m).card)) = δ
    simp only [Finset.card_singleton,Finset.card_pair hij,pow_one]
    exact independent_singleton_pair_min hm p hp0.le hhalf
  have hδ : 0 < δ := mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hδquarter : δ ≤ 1/4 := by
    have hpow : (1-p)^(m-2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)
    have hmul : δ ≤ p^2 := by
      dsimp only [δ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (sq_nonneg p)
    nlinarith [sq_nonneg (p-1/2)]
  have hcoeff : δ⁻¹ = coeff := by
    dsimp only [δ,p,coeff]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  obtain ⟨o,ho,hopt,hbounds⟩ := edgeSubset_exists_integer_harmonic_runtime
    ends hends hnoloop W hw penalty hpenalty law i j hij (hmass _) (hmass _) hambient
  obtain ⟨wmax,hatt,hmax,_henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun k => (hwR k).le) (by omega)
  let B : ℝ := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  have hoptone : (1 : ℝ) ≤ C o :=
    edgeSubset_integer_tree_cost_one_le ends hends hnoloop W hw i o ho
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  dsimp only
  intro x hx
  let n := (I x-I o).toNat
  have hIcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : z k = true <;> simp [hk]
  have hInonneg : 0 ≤ I x-I o := by
    have hr : (0 : ℝ) ≤ ((I x-I o : ℤ) : ℝ) := by
      rw [Int.cast_sub,hIcast x,hIcast o]
      exact sub_nonneg.mpr (hopt x hx.connected)
    exact_mod_cast hr
  have hncast : (n : ℝ) = C x-C o := by
    have hi : (n : ℤ) = I x-I o := Int.toNat_of_nonneg hInonneg
    have hr := congrArg (fun t : ℤ => (t : ℝ)) hi
    simpa only [Int.cast_natCast,Int.cast_sub,hIcast] using hr
  have hcost := edgeSubset_tree_cost_le_wmax ends hends hnoloop w wmax hmax x hx
  have hB : (n : ℝ)+1 ≤ B := by
    change C x ≤ B at hcost
    linarith only [hncast,hcost,hoptone]
  have heuler := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).trans
    Real.eulerMascheroniConstant_lt_two_thirds
  change harmonicReal n-Real.log ((n : ℝ)+1) < (2 : ℝ)/3 at heuler
  have hlog : Real.log ((n : ℝ)+1) ≤ Real.log B :=
    Real.log_le_log (by positivity) hB
  have hbudget : harmonicReal n+δ ≤ 1+Real.log B := by
    linarith only [heuler,hlog,hδquarter]
  have hform : δ⁻¹*harmonicReal n+1 ≤ coeff*(1+Real.log B) := by
    have h := mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hδ.le)
    rw [mul_add,inv_mul_cancel₀ hδ.ne'] at h
    simpa only [hcoeff] using h
  have hs := hbounds x hx.connected
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
    ENNReal.ofReal ((min (law.weight {i}) (law.weight {i,j}))⁻¹*harmonicReal n) at hs
  rw [hrate] at hs
  obtain ⟨hindex,heval⟩ := edgeSubset_optimum_query_clock
    ends w hwR penalty hpenalty law o hopt x hx.connected
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) =
    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x at hindex
  refine ⟨?_,?_⟩
  · rw [hindex]
    exact hs.trans (ENNReal.ofReal_le_ofReal (by linarith only [hform]))
  · rw [heval]
    have hnn : 0 ≤ δ⁻¹*harmonicReal n := mul_nonneg (inv_nonneg.mpr hδ.le) (harmonicReal_nonneg n)
    have hsum : ENNReal.ofReal (δ⁻¹*harmonicReal n)+1 =
        ENNReal.ofReal (δ⁻¹*harmonicReal n+1) := by
      rw [ENNReal.ofReal_add hnn (by norm_num)]
      norm_num
    exact (add_le_add hs (le_refl (1 : ENNReal))).trans
      (hsum.trans_le (ENNReal.ofReal_le_ofReal hform))


namespace StaticUnaryUnbiasedMutation

/-- The source zero-to-two mutation:keep every nonempty independent-bit draw
and replace an empty draw by one uniformly chosen unordered coordinate pair. -/
noncomputable def zeroToTwoBitLaw {m : ℕ} (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StaticUnaryUnbiasedMutation m := by
  classical
  let L := independentBitLaw (n := m) p hp0 hp1
  let U := uniformTwoBitLaw hm
  refine
    { weight := fun M => (if M.card = 0 then 0 else L.weight M)+L.weight ∅*U.weight M
      weight_nonneg := ?_
      weight_sum := ?_
      card_invariant := ?_ }
  · intro M
    apply add_nonneg
    · split_ifs
      · exact le_rfl
      · exact L.weight_nonneg M
    · exact mul_nonneg (L.weight_nonneg ∅) (U.weight_nonneg M)
  · have he (M : MutationMask m) :
        (if M.card = 0 then 0 else L.weight M) =
          L.weight M-(if M = ∅ then L.weight ∅ else 0) := by
      by_cases hM : M = ∅
      · subst M
        simp
      · have hc : M.card ≠ 0 := fun h => hM (Finset.card_eq_zero.mp h)
        simp [hM,hc]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      L.weight_sum,U.weight_sum]
    simp
  · intro A B h
    rw [h,L.card_invariant h,U.card_invariant h]

/-- Exact ALL-radius source probabilities for zero-to-two mutation,and derived
strict positivity of every nonempty mask at every interior bit rate. -/
theorem zeroToTwoBitLaw_mask_probabilities {m : ℕ} (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ M : MutationMask m,
      (zeroToTwoBitLaw hm p hp0 hp1).weight M =
        (if M.card = 0 then 0 else p^M.card*(1-p)^(m-M.card))+
          (if M.card = 2 then (1-p)^m*(2/((m : ℝ)*((m : ℝ)-1))) else 0)) ∧
    (0 < p → p < 1 → ∀ M : MutationMask m, M.Nonempty →
      0 < (zeroToTwoBitLaw hm p hp0 hp1).weight M) := by
  classical
  constructor
  · intro M
    change (if M.card = 0 then 0 else mutationMaskWeight p M)+
      mutationMaskWeight p (∅ : MutationMask m)*(uniformTwoBitLaw hm).weight M = _
    rw [uniformTwoBitLaw_weight]
    simp only [mutationMaskWeight,Finset.card_empty,pow_zero,Nat.sub_zero,one_mul,
      mul_ite,mul_zero]
  · intro hp hp' M hM
    have hc : M.card ≠ 0 := Finset.card_ne_zero.mpr hM
    change 0 < (if M.card = 0 then 0 else mutationMaskWeight p M)+
      mutationMaskWeight p (∅ : MutationMask m)*(uniformTwoBitLaw hm).weight M
    rw [if_neg hc]
    have hbase : 0 < mutationMaskWeight p M :=
      mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
    exact hbase.trans_le (le_add_of_nonneg_right
      (mul_nonneg (mutationMaskWeight_nonneg hp0 hp1 _) ((uniformTwoBitLaw hm).weight_nonneg M)))

end StaticUnaryUnbiasedMutation

/-- On a source-valid simple graph with at most three coordinates,actual
selection preserves treehood under EVERY mask. No mutation-law premise is used. -/
theorem edgeSubset_selected_tree_of_small_dimension
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) (hm : m ≤ 3)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (M : MutationMask m) :
    (edgeSubsetGraph ends
      (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)).IsTree := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let y := selectedAfterMask (edgeSubsetFitness ends w penalty) x M
  have hy := edgeSubset_selected_connected_cost_le ends w (fun i => (hw i).le)
    penalty hpenalty x hx.connected M
  refine ⟨hy.1,?_⟩
  change (edgeSubsetGraph ends y).IsAcyclic
  by_contra hcycle
  obtain ⟨v,c,hc⟩ : ∃ v, ∃ c : (edgeSubsetGraph ends y).Walk v v, c.IsCycle := by
    simpa only [SimpleGraph.IsAcyclic,not_forall,not_not] using hcycle
  have h3 : 3 ≤ Nat.card (edgeSubsetGraph ends y).edgeSet := by
    have h := hc.three_le_length.trans hc.isTrail.length_le_card_edgeFinset
    simpa only [SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card] using h
  rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop y] at h3
  have hycount : oneCount y = m := by have := oneCount_le y; omega
  have hyzero : zeroCount y = 0 := by
    have h := oneCount_add_zeroCount y
    omega
  have hyfull : y = allOnes m := (zeroCount_eq_zero_iff_allOnes y).mp hyzero
  have hxne : x ≠ allOnes m := by
    intro hxfull
    have hxy : x = y := hxfull.trans hyfull.symm
    have ha : (edgeSubsetGraph ends y).IsAcyclic := by rw [← hxy]; exact hx.isAcyclic
    exact ha c hc
  have hex : ∃ i, x i = false := by
    by_contra h
    apply hxne
    funext i
    cases hi : x i with
    | false => exact False.elim (h ⟨i,hi⟩)
    | true => rfl
  obtain ⟨i,hi⟩ := hex
  have hlt : (∑ k, if x k then w k else 0) < ∑ k, w k := by
    apply Finset.sum_lt_sum
    · intro k _
      split_ifs
      · exact le_rfl
      · exact (hw k).le
    · exact ⟨i,Finset.mem_univ _,by simpa only [hi,Bool.false_eq_true,ite_false] using hw i⟩
  have hle : (∑ k, if y k then w k else 0) ≤ ∑ k, if x k then w k else 0 := hy.2
  rw [hyfull] at hle
  simp only [allOnes,ite_true] at hle
  exact (not_lt_of_ge hle) hlt


namespace StaticUnaryUnbiasedMutation

/-- The actual standard-rate zero-to-two singleton/pair probabilities have the
source pair coefficient as their minimum on the justified domain `m>=4`.
The separate small-dimension tree argument is not replaced by a rate assumption. -/
theorem zeroToTwoBitLaw_standard_pair_min {m : ℕ} (hm : 4 ≤ m)
    (i j : Fin m) (hij : i ≠ j) :
    let p := 1/(m : ℝ)
    let law := zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) ∧
      law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) ∧
      min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} := by
  classical
  let p := 1/(m : ℝ)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hm1 : (0 : ℝ) < (m : ℝ)-1 := by linarith only [hmR]
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hp1 : p < 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hmR
    change p ≤ 1/4 at h
    exact h.trans_lt (by norm_num)
  let law := zeroToTwoBitLaw (m := m) (by omega) p hp0.le hp1.le
  have weights := (zeroToTwoBitLaw_mask_probabilities (m := m) (by omega) p hp0.le hp1.le).1
  have hsingle : law.weight {i} = p*(1-p)^(m-1) := by
    rw [weights]
    simp
  have hpair : law.weight {i,j} = p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1))) := by
    rw [weights]
    simp only [Finset.card_pair hij,OfNat.ofNat_ne_zero,if_false,if_true]
  have hpow1 : (1-p)^(m-1) = (1-p)^(m-2)*(1-p) := by
    rw [show m-1 = (m-2)+1 by omega,pow_succ]
  have hpow2 : (1-p)^m = (1-p)^(m-2)*(1-p)^2 := by
    conv_lhs => rw [show m = (m-2)+2 by omega,pow_add]
  have hs : law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) := by
    rw [hsingle,hpow1]
    calc
      p*((1-p)^(m-2)*(1-p)) = (1-p)^(m-2)*(p*(1-p)) := by ring
      _ = _ := by
        congr 1
        dsimp only [p]
        field_simp [hm0.ne']
  have hq : law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) := by
    rw [hpair,hpow2]
    calc
      p^2*(1-p)^(m-2)+((1-p)^(m-2)*(1-p)^2)*(2/((m : ℝ)*((m : ℝ)-1))) =
          (1-p)^(m-2)*(p^2+(1-p)^2*(2/((m : ℝ)*((m : ℝ)-1)))) := by ring
      _ = _ := by
        congr 1
        dsimp only [p]
        field_simp [hm0.ne',hm1.ne']
        ring
  have hnum : 3*(m : ℝ)-2 ≤ (m : ℝ)*((m : ℝ)-1) := by
    have hprod : 0 ≤ (m : ℝ)*((m : ℝ)-4) := mul_nonneg hm0.le (sub_nonneg.mpr hmR)
    nlinarith only [hprod]
  have hfrac : (3*(m : ℝ)-2)/(m : ℝ)^3 ≤ ((m : ℝ)-1)/(m : ℝ)^2 := by
    have he : ((m : ℝ)-1)/(m : ℝ)^2 = ((m : ℝ)*((m : ℝ)-1))/(m : ℝ)^3 := by
      field_simp [hm0.ne']
    rw [he]
    exact div_le_div_of_nonneg_right hnum (pow_nonneg hm0.le _)
  have horder : law.weight {i,j} ≤ law.weight {i} := by
    rw [hq,hs]
    exact mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  exact ⟨hs,hq,min_eq_right horder⟩

end StaticUnaryUnbiasedMutation


private theorem edgeSubset_tree_eq_allOnes_of_two
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2) (hm : m = 2)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) : x = allOnes m := by
  classical
  let A := edgeSubsetGraph ends (allOnes m)
  have he : A.edgeFinset.card = m := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card]
    change Nat.card (edgeSubsetGraph ends (allOnes m)).edgeSet = m
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,oneCount_allOnes]
  have hbound := A.card_edgeFinset_le_card_choose_two
  rw [he,hm] at hbound
  have hv : 3 ≤ Fintype.card V := by
    by_contra h
    have hs : Fintype.card V ≤ 2 := by omega
    have hb := Nat.choose_le_choose 2 hs
    norm_num at hb
    omega
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hx).2
  rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,Nat.card_eq_fintype_card] at hc
  have hxle := oneCount_le x
  have hzero : zeroCount x = 0 := by
    have hz := oneCount_add_zeroCount x
    omega
  exact (zeroCount_eq_zero_iff_allOnes x).mp hzero

/-- Actual standard zero-to-two mutation has the uniform integer-weight
optimum-tree query and physical evaluation bounds,including initialization.
Both support branches and the m=2 initial-optimum case are proved internally. -/
theorem edgeSubset_zeroToTwo_integer_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        let K := q⁻¹*(1+Real.log (((Nat.card V-1 : ℕ) : ℝ)*wmax))
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) ≤
            ENNReal.ofReal K ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal K := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let I := fun z : BitString m => ∑ k, if z k then W k else 0
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hmR)
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p hp0.le hp1.le
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let J := edgeSubset_queryTransition ends w penalty law
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  have weights := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).1
  have hq : law.weight {i,j} = q := by
    rw [weights]
    simp only [Finset.card_pair hij,OfNat.ofNat_ne_zero,if_false,if_true]
    rfl
  have hqpos : 0 < q := by
    rw [← hq]
    exact (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).2
      hp0 hp1 {i,j} ⟨i,by simp⟩
  let D := fun z : BitString m =>
    if 4 ≤ m then (edgeSubsetGraph ends z).Connected else (edgeSubsetGraph ends z).IsTree
  have hDconn (z : BitString m) (hz : D z) : (edgeSubsetGraph ends z).Connected := by
    by_cases h4 : 4 ≤ m
    · simpa only [D,if_pos h4] using hz
    · exact (show (edgeSubsetGraph ends z).IsTree by simpa only [D,if_neg h4] using hz).connected
  have hDstep (z : BitString m) (hz : D z) (M : MutationMask m) :
      D (selectedAfterMask (edgeSubsetFitness ends w penalty) z M) := by
    by_cases h4 : 4 ≤ m
    · have hy := edgeSubset_selected_connected_cost_le ends w (fun k => (hwR k).le)
        penalty hpenalty z (hDconn z hz) M
      simpa only [D,if_pos h4] using hy.1
    · have ht : (edgeSubsetGraph ends z).IsTree := by simpa only [D,if_neg h4] using hz
      have hy := edgeSubset_selected_tree_of_small_dimension ends hends hnoloop w hwR
        penalty hpenalty (by omega) z ht M
      simpa only [D,if_neg h4] using hy
  have hDdrift (z o : BitString m) (hz : D z) (ho : (edgeSubsetGraph ends o).IsTree) :
      q*(C z-C o) ≤ C z-expectedValueAfter P C z := by
    by_cases h4 : 4 ≤ m
    · have hmin := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min h4 i j hij).2.2
      change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
      have hd := edgeSubset_connected_weight_drift_ge ends hends hnoloop z o
        (hDconn z hz) ho.connected w hwR penalty hpenalty law i j hij
      change (min (law.weight {i}) (law.weight {i,j}))*(C z-C o) ≤ C z-expectedValueAfter P C z at hd
      rw [hmin,hq] at hd
      exact hd
    · have ht : (edgeSubsetGraph ends z).IsTree := by simpa only [D,if_neg h4] using hz
      have hd := edgeSubset_tree_weight_drift_ge ends hends hnoloop z o ht ho.connected
        w (fun k => (hwR k).le) penalty hpenalty law i j hij
      change law.weight {i,j}*(C z-C o) ≤ C z-expectedValueAfter P C z at hd
      rw [hq] at hd
      exact hd
  obtain ⟨o,ho,hopt,hbounds⟩ := edgeSubset_exists_integer_harmonic_on_support
    ends W hw penalty hpenalty law D hDconn hDstep q hqpos hDdrift hambient
  obtain ⟨wmax,hatt,hmax,_henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun k => (hwR k).le) (by omega)
  let B : ℝ := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  have hoptone : (1 : ℝ) ≤ C o :=
    edgeSubset_integer_tree_cost_one_le ends hends hnoloop W hw i o ho
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  dsimp only
  intro x hx
  have hDx : D x := by
    by_cases h4 : 4 ≤ m
    · simpa only [D,if_pos h4] using hx.connected
    · simpa only [D,if_neg h4] using hx
  let n := (I x-I o).toNat
  have hIcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : z k = true <;> simp [hk]
  have hInonneg : 0 ≤ I x-I o := by
    have hr : (0 : ℝ) ≤ ((I x-I o : ℤ) : ℝ) := by
      rw [Int.cast_sub,hIcast x,hIcast o]
      exact sub_nonneg.mpr (hopt x hx.connected)
    exact_mod_cast hr
  have hncast : (n : ℝ) = C x-C o := by
    have hi : (n : ℤ) = I x-I o := Int.toNat_of_nonneg hInonneg
    have hr := congrArg (fun t : ℤ => (t : ℝ)) hi
    simpa only [Int.cast_natCast,Int.cast_sub,hIcast] using hr
  have hcost := edgeSubset_tree_cost_le_wmax ends hends hnoloop w wmax hmax x hx
  have hB : (n : ℝ)+1 ≤ B := by
    change C x ≤ B at hcost
    linarith only [hncast,hcost,hoptone]
  have hbudget : harmonicReal n+q ≤ 1+Real.log B := by
    by_cases hm2 : m = 2
    · have hxo : x = o :=
        (edgeSubset_tree_eq_allOnes_of_two ends hends hnoloop hm2 x hx).trans
          (edgeSubset_tree_eq_allOnes_of_two ends hends hnoloop hm2 o ho).symm
      have hn0 : n = 0 := by simp only [n,hxo,sub_self,Int.toNat_zero]
      have hqone : q ≤ 1 := by norm_num [q,p,hm2]
      have hB1 : (1 : ℝ) ≤ B := by simpa only [hn0,Nat.cast_zero,zero_add] using hB
      rw [hn0,harmonicReal_zero,zero_add]
      have hlog := Real.log_nonneg hB1
      linarith only [hqone,hlog]
    · have hm3 : 3 ≤ m := by omega
      have hquarter : q ≤ 1/4 := by
        by_cases he3 : m = 3
        · norm_num [q,p,he3]
        · have h4 : 4 ≤ m := by omega
          have hmin := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min h4 i j hij).2.2
          change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
          have hsingle : law.weight {i} = p*(1-p)^(m-1) := by rw [weights]; simp
          have hpow : (1-p)^(m-1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith only [hp0])
          have hsp : law.weight {i} ≤ p := by
            rw [hsingle]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hp0.le
          have h4R : (4 : ℝ) ≤ m := by exact_mod_cast h4
          have hpquarter : p ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h4R
          calc
            q = law.weight {i,j} := hq.symm
            _ = min (law.weight {i}) (law.weight {i,j}) := hmin.symm
            _ ≤ law.weight {i} := min_le_left _ _
            _ ≤ p := hsp
            _ ≤ 1/4 := hpquarter
      have heuler := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).trans
        Real.eulerMascheroniConstant_lt_two_thirds
      change harmonicReal n-Real.log ((n : ℝ)+1) < (2 : ℝ)/3 at heuler
      have hlog : Real.log ((n : ℝ)+1) ≤ Real.log B := Real.log_le_log (by positivity) hB
      linarith only [heuler,hlog,hquarter]
  have hform : q⁻¹*harmonicReal n+1 ≤ q⁻¹*(1+Real.log B) := by
    have h := mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hqpos.le)
    rw [mul_add,inv_mul_cancel₀ hqpos.ne'] at h
    exact h
  have hs := hbounds x hDx
  change runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x ≤
    ENNReal.ofReal (q⁻¹*harmonicReal n) at hs
  obtain ⟨hindex,heval⟩ := edgeSubset_optimum_query_clock
    ends w hwR penalty hpenalty law o hopt x hx.connected
  change runtimeSup J {b | (edgeSubsetGraph ends b.2).IsTree ∧ C b.2 ≤ C o} (x,x) =
    runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o} x at hindex
  refine ⟨?_,?_⟩
  · rw [hindex]
    exact hs.trans (ENNReal.ofReal_le_ofReal (by linarith only [hform]))
  · rw [heval]
    have hnn : 0 ≤ q⁻¹*harmonicReal n := mul_nonneg (inv_nonneg.mpr hqpos.le) (harmonicReal_nonneg n)
    have hsum : ENNReal.ofReal (q⁻¹*harmonicReal n)+1 =
        ENNReal.ofReal (q⁻¹*harmonicReal n+1) := by
      rw [ENNReal.ofReal_add hnn (by norm_num)]
      norm_num
    exact (add_le_add hs (le_refl (1 : ENNReal))).trans
      (hsum.trans_le (ENNReal.ofReal_le_ofReal hform))


private theorem edgeSubset_joint_finiteHorizon_le_selected
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m)
    (S : Set (BitString m)) [DecidablePred (fun z => z ∈ S)]
    (N : ℕ) (a : BitString m × BitString m)
    (hrel : a.1 ∈ S → a.2 ∈ S) :
    finiteHorizonRuntime (edgeSubset_queryTransition ends w penalty law) {b | b.2 ∈ S} N a ≤
      finiteHorizonRuntime (law.transition (edgeSubsetFitness ends w penalty)) S N a.1 := by
  classical
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let Q : Set (BitString m × BitString m) := {b | b.2 ∈ S}
  let step : (BitString m × BitString m) → MutationMask m → BitString m × BitString m :=
    fun b M => (selectedAfterMask fit b.1 M,mutateWithMask b.1 M)
  have hP : IsStochastic P := law.transition_stochastic fit
  change a.1 ∈ S → a ∈ Q at hrel
  change finiteHorizonRuntime J Q N a ≤ finiteHorizonRuntime P S N a.1
  induction N generalizing a with
  | zero => exact le_rfl
  | succ N ih =>
    by_cases hs : a.1 ∈ S
    · have hq : a ∈ Q := hrel hs
      rw [finiteHorizonRuntime_succ_of_mem J Q N a hq,
        finiteHorizonRuntime_succ_of_mem P S N a.1 hs]
    · by_cases hq : a ∈ Q
      · rw [finiteHorizonRuntime_succ_of_mem J Q N a hq]
        exact finiteHorizonRuntime_nonneg P S hP (N+1) a.1
      · rw [finiteHorizonRuntime_succ_of_not_mem J Q N a hq,
          finiteHorizonRuntime_succ_of_not_mem P S N a.1 hs]
        apply add_le_add le_rfl
        unfold expectedValueAfter
        change (∑ b, pushforwardWeight law.weight (step a) b*finiteHorizonRuntime J Q N b) ≤
          ∑ z, pushforwardWeight law.weight (selectedAfterMask fit a.1) z*finiteHorizonRuntime P S N z
        rw [pushforwardWeight_expectation,pushforwardWeight_expectation]
        apply Finset.sum_le_sum
        intro M _
        have hr : (step a M).1 ∈ S → step a M ∈ Q := by
          intro hg
          change selectedAfterMask fit a.1 M ∈ S at hg
          change mutateWithMask a.1 M ∈ S
          by_cases ha : Accepts fit a.1 (mutateWithMask a.1 M)
          · rw [show selectedAfterMask fit a.1 M = mutateWithMask a.1 M from
              elitistSelect_of_accepts _ _ _ ha] at hg
            exact hg
          · rw [show selectedAfterMask fit a.1 M = a.1 from
              elitistSelect_of_rejects _ _ _ ha] at hg
            exact False.elim (hs hg)
        exact mul_le_mul_of_nonneg_left (ih (step a M) hr) (law.weight_nonneg M)

/-- For ANY target,the original raw-query clock is no later in expectation
than the selected-state clock. Physical evaluations add initialization1;
rejected successful queries,already-hit states and infinite clocks are retained. -/
theorem edgeSubset_query_runtime_le_selected
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (w : Fin m → ℝ) (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m)
    (S : Set (BitString m)) [DecidablePred (fun z => z ∈ S)] (x : BitString m) :
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    runtimeSup J {a | a.2 ∈ S} (x,x) ≤ runtimeSup P S x ∧
      (∫⁻ path : ℕ → (BitString m × BitString m),
        transitionTrajectoryFirstHittingTime {a | a.2 ∈ S} (x,x) path + 1
        ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
        runtimeSup P S x+1 := by
  classical
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let J := edgeSubset_queryTransition ends w penalty law
  let Q : Set (BitString m × BitString m) := {a | a.2 ∈ S}
  have hclock : runtimeSup J Q (x,x) ≤ runtimeSup P S x := by
    unfold runtimeSup
    apply iSup_mono
    intro N
    exact ENNReal.ofReal_le_ofReal (edgeSubset_joint_finiteHorizon_le_selected
      ends w penalty law S N (x,x) (fun h => h))
  refine ⟨hclock,?_⟩
  rw [MeasureTheory.lintegral_add_right _ measurable_const]
  rw [transitionTrajectoryFirstHittingTime_lintegral_eq_runtimeSup]
  simpa using add_le_add_right hclock (1 : ENNReal)

/-- Actual cost drift at a connected cyclic genotype with positive integer
weights is at least ONE specified singleton mask probability. The accepted
deleted coordinate and its integer unit gain are constructed,not assumed. -/
theorem edgeSubset_cyclic_integer_weight_drift_ge_singleton
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i : Fin m)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    law.weight {i} ≤ C x-
      expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let fit := edgeSubsetFitness ends w penalty
  let gain := fun M : MutationMask m => C x-C (selectedAfterMask fit x M)
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  obtain ⟨j,_hj,_hsel,_hc,hcost,_hfit⟩ :=
    edgeSubset_cyclic_exists_accepted_singleton_deletion ends w hwR penalty x hconn hcycle
  change C (selectedAfterMask fit x {j}) = C x-w j at hcost
  have hwj : (1 : ℝ) ≤ w j := by
    have h : (1 : ℤ) ≤ W j := by have := hw j; omega
    change (1 : ℝ) ≤ (W j : ℝ)
    exact_mod_cast h
  have hunit : (1 : ℝ) ≤ gain {j} := by dsimp only [gain]; linarith only [hcost,hwj]
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w (fun k => (hwR k).le)
      penalty hpenalty x hconn M).2
  have hmass : law.weight {j} = law.weight {i} := law.card_invariant (by simp)
  have hsum : law.weight {i} ≤ ∑ M, law.weight M*gain M := by
    calc
      law.weight {i} = law.weight {j}*1 := by rw [hmass,mul_one]
      _ ≤ law.weight {j}*gain {j} := mul_le_mul_of_nonneg_left hunit (law.weight_nonneg _)
      _ ≤ ∑ M, law.weight M*gain M :=
        Finset.single_le_sum (fun M _ => mul_nonneg (law.weight_nonneg M) (hgain M))
          (Finset.mem_univ ({j} : MutationMask m))
  have heq : (∑ M, law.weight M*gain M) = C x-expectedValueAfter (law.transition fit) C x := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit x) C
    change (∑ M, law.weight M*(C x-C (selectedAfterMask fit x M))) =
      C x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*C y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- Scalar prerequisite for literal positive-threshold MST hitting. The linear
and logarithmic branches agree at the positive threshold;the high-gap scaled
decrement holds even when the successor crosses into the linear branch. -/
theorem edgeSubset_thresholdPotential_scalar (s : ℝ) (hs : 0 < s) :
    let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
    (∀ g, 0 ≤ g → 0 ≤ f g) ∧ MonotoneOn f (Set.Ici 0) ∧
      ∀ g b, s ≤ g → 0 ≤ b → b ≤ g → g-b ≤ g*(f g-f b) := by
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  have hhigh (g : ℝ) (hsg : s ≤ g) : f g = 1+Real.log (g/s) := by
    by_cases hgs : g ≤ s
    · have he : g = s := le_antisymm hgs hsg
      subst g
      simp [f,hs.ne']
    · simp only [f,if_neg hgs]
  have hlog (g : ℝ) (hsg : s ≤ g) : 0 ≤ Real.log (g/s) :=
    Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa using hsg))
  change (∀ g, 0 ≤ g → 0 ≤ f g) ∧ MonotoneOn f (Set.Ici 0) ∧
    ∀ g b, s ≤ g → 0 ≤ b → b ≤ g → g-b ≤ g*(f g-f b)
  refine ⟨?_,?_,?_⟩
  · intro g hg
    by_cases hgs : g ≤ s
    · simpa only [f,if_pos hgs] using div_nonneg hg hs.le
    · rw [hhigh g (le_of_not_ge hgs)]
      linarith only [hlog g (le_of_not_ge hgs)]
  · intro b hb g hg hbg
    by_cases hbs : b ≤ s
    · by_cases hgs : g ≤ s
      · simp only [f,if_pos hbs,if_pos hgs]
        exact div_le_div_of_nonneg_right hbg hs.le
      · rw [show f b = b/s from if_pos hbs,hhigh g (le_of_not_ge hgs)]
        have hb1 : b/s ≤ 1 := (div_le_one hs).mpr hbs
        linarith only [hb1,hlog g (le_of_not_ge hgs)]
    · have hsb : s ≤ b := le_of_not_ge hbs
      rw [hhigh b hsb,hhigh g (hsb.trans hbg)]
      apply add_le_add le_rfl
      exact Real.log_le_log (div_pos (hs.trans_le hsb) hs)
        (div_le_div_of_nonneg_right hbg hs.le)
  · intro g b hsg hb hbg
    have hg : 0 < g := hs.trans_le hsg
    have hdrop : 1-b/g ≤ f g-f b := by
      rw [hhigh g hsg]
      by_cases hsb : s ≤ b
      · rw [hhigh b hsb]
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hg (hs.trans_le hsb))
        simp only [inv_div] at h
        rw [Real.log_div hg.ne' (hs.trans_le hsb).ne'] at h
        rw [Real.log_div hg.ne' hs.ne',Real.log_div (hs.trans_le hsb).ne' hs.ne']
        linarith only [h]
      · have hbs : b ≤ s := le_of_not_ge hsb
        rw [show f b = b/s from if_pos hbs]
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hg hs)
        simp only [inv_div] at h
        have hr : 0 ≤ 1-s/g := sub_nonneg.mpr ((div_le_one hg).mpr hsg)
        have hb1 : b/s ≤ 1 := (div_le_one hs).mpr hbs
        have hp := mul_le_mul_of_nonneg_right hb1 hr
        have he : (b/s)*(1-s/g) = b/s-b/g := by
          field_simp
        rw [he,one_mul] at hp
        linarith only [h,hp]
    have h := mul_le_mul_of_nonneg_left hdrop hg.le
    have he : g*(1-b/g) = g-b := by field_simp
    rwa [he] at h


/-- Original selected-state mixed-potential drift for the literal integer MST
threshold target. The intrinsic optimizer and all mask invariants are derived;
the actual two-regime minimum rate needs no source calibration assumption. -/
theorem edgeSubset_exists_integer_threshold_potential_drift
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let δ := min (law.weight {i}) (law.weight {i,j})
    let s := (k : ℝ)+1
    let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
      let F := fun z : BitString m =>
        if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then f (C z-C o) else 0
      (∀ z, 0 ≤ F z) ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → (F z = 0 ↔ z ∈ T)) ∧
      ∀ x, (edgeSubsetGraph ends x).Connected → x ∉ T →
        min δ (law.weight {i}/s) ≤ F x-expectedValueAfter P F x := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let δ := min (law.weight {i}) (law.weight {i,j})
  let s := (k : ℝ)+1
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,hzero,_hthresholds⟩ :=
    edgeSubset_exists_connected_optimum_target_gaps ends w hwR hambient
  refine ⟨o,ho,hopt,?_⟩
  let G := fun z : BitString m => C z-C o
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let F := fun z : BitString m =>
    if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then f (G z) else 0
  change (∀ z, 0 ≤ F z) ∧
    (∀ z, (edgeSubsetGraph ends z).Connected → (F z = 0 ↔ z ∈ T)) ∧
    ∀ x, (edgeSubsetGraph ends x).Connected → x ∉ T →
      min δ (law.weight {i}/s) ≤ F x-expectedValueAfter P F x
  obtain ⟨hfnonneg,_hfmono,hscale⟩ := edgeSubset_thresholdPotential_scalar s hs
  have hG (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : 0 ≤ G z :=
    sub_nonneg.mpr (hopt z hz)
  have hFactive (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) (hb : z ∉ T) :
      F z = f (G z) := if_pos ⟨hz,hb⟩
  have hclip (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : F z ≤ f (G z) := by
    by_cases ha : (edgeSubsetGraph ends z).Connected ∧ z ∉ T
    · exact (if_pos ha).le
    · rw [show F z = 0 from if_neg ha]
      exact hfnonneg _ (hG z hz)
  have hFnonneg (z : BitString m) : 0 ≤ F z := by
    by_cases ha : (edgeSubsetGraph ends z).Connected ∧ z ∉ T
    · rw [show F z = f (G z) from if_pos ha]
      exact hfnonneg _ (hG z ha.1)
    · rw [show F z = 0 from if_neg ha]
  have hFzero (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : F z = 0 ↔ z ∈ T := by
    by_cases hb : z ∈ T
    · rw [show F z = 0 from if_neg (by intro h; exact h.2 hb)]
      exact iff_of_true rfl hb
    · have hgpos : 0 < G z := by
        by_contra hn
        have ht := (hzero z hz).mp (le_of_not_gt hn)
        apply hb
        exact ⟨ht.1,by dsimp only [C] at *; linarith only [ht.2,Nat.cast_nonneg (α := ℝ) k]⟩
      have hfpos : 0 < f (G z) := by
        by_cases hgs : G z ≤ s
        · simpa only [f,if_pos hgs] using div_pos hgpos hs
        · have hl : 0 ≤ Real.log (G z/s) :=
            Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith only [le_of_not_ge hgs]))
          simp only [f,if_neg hgs]
          linarith only [hl]
      rw [hFactive z hz hb]
      exact iff_of_false (ne_of_gt hfpos) hb
  have hexp (x : BitString m) (H : BitString m → ℝ) :
      H x-expectedValueAfter P H x =
        ∑ M, law.weight M*(H x-H (selectedAfterMask fit x M)) := by
    change H x-(∑ z, pushforwardWeight law.weight (selectedAfterMask fit x) z*H z) = _
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  refine ⟨hFnonneg,hFzero,?_⟩
  intro x hx hb
  let next := selectedAfterMask fit x
  have hnext (M : MutationMask m) :
      (edgeSubsetGraph ends (next M)).Connected ∧ C (next M) ≤ C x :=
    edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le) penalty hpenalty x hx M
  have hGnext (M : MutationMask m) : 0 ≤ G (next M) ∧ G (next M) ≤ G x :=
    ⟨hG _ (hnext M).1,sub_le_sub_right (hnext M).2 _⟩
  rw [hexp x F]
  by_cases hhigh : s ≤ G x
  · have hgpos : 0 < G x := hs.trans_le hhigh
    have hpoint (M : MutationMask m) :
        C x-C (next M) ≤ G x*(F x-F (next M)) := by
      have h := hscale (G x) (G (next M)) hhigh (hGnext M).1 (hGnext M).2
      have hc := hclip (next M) (hnext M).1
      rw [hFactive x hx hb]
      dsimp only [G] at h ⊢
      nlinarith only [h,hc,hgpos]
    have hcost := edgeSubset_connected_weight_drift_ge
      ends hends hnoloop x o hx ho.connected w hwR penalty hpenalty law i j hij
    change δ*G x ≤ C x-expectedValueAfter P C x at hcost
    rw [hexp x C] at hcost
    have hsum : δ*G x ≤ G x*∑ M, law.weight M*(F x-F (next M)) := by
      calc
        δ*G x ≤ ∑ M, law.weight M*(C x-C (next M)) := hcost
        _ ≤ ∑ M, law.weight M*(G x*(F x-F (next M))) :=
          Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
        _ = G x*∑ M, law.weight M*(F x-F (next M)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro M _
          ring
    have hd : δ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
      (mul_le_mul_iff_right₀ hgpos).mp (by simpa only [mul_comm δ (G x)] using hsum)
    exact (min_le_left _ _).trans hd
  · have hlow : G x < s := lt_of_not_ge hhigh
    have hgap : G x ≤ (k : ℝ) := by
      by_contra hn
      have h := integer_edgeCost_gap_ge_succ W x o k (lt_of_not_ge hn)
      exact (not_le_of_gt hlow) h
    have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
      intro ha
      apply hb
      exact ⟨⟨hx,ha⟩,by dsimp only [G] at hgap; linarith only [hgap]⟩
    have hpoint (M : MutationMask m) :
        (C x-C (next M))/s ≤ F x-F (next M) := by
      have hc := hclip (next M) (hnext M).1
      have hl : G (next M) ≤ s := (hGnext M).2.trans hlow.le
      rw [show f (G (next M)) = G (next M)/s from if_pos hl] at hc
      rw [hFactive x hx hb,show f (G x) = G x/s from if_pos hlow.le]
      dsimp only [G] at hc ⊢
      simp only [sub_div] at hc ⊢
      linarith only [hc]
    have hcost := edgeSubset_cyclic_integer_weight_drift_ge_singleton
      ends W hw penalty hpenalty law i x hx hcycle
    change law.weight {i} ≤ C x-expectedValueAfter P C x at hcost
    rw [hexp x C] at hcost
    have hsum : law.weight {i}/s ≤ ∑ M, law.weight M*(F x-F (next M)) := by
      calc
        law.weight {i}/s ≤ (∑ M, law.weight M*(C x-C (next M)))/s :=
          div_le_div_of_nonneg_right hcost hs.le
        _ = ∑ M, law.weight M*((C x-C (next M))/s) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro M _
          ring
        _ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
          Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
    exact (min_le_right _ _).trans hsum


/-- Actual integer initial-tree threshold runtime for positive singleton/pair
laws,at the derived two-regime coefficient. The original selected and raw-query
clocks share the same internally constructed optimizer and maximum;physical
evaluations retain initialization1. No published coefficient ordering is assumed. -/
theorem edgeSubset_integer_threshold_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal R+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let s := (k : ℝ)+1
  let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hη : 0 < η := lt_min (lt_min hsingle hpair) (div_pos hsingle hs)
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,hFnonneg,hFzero,hdrift⟩ :=
    edgeSubset_exists_integer_threshold_potential_drift ends hends hnoloop W hw
      penalty hpenalty law i j hij hambient k
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let F := fun z : BitString m =>
    if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then f (C z-C o) else 0
  change ∀ z, 0 ≤ F z at hFnonneg
  change ∀ z, (edgeSubsetGraph ends z).Connected → (F z = 0 ↔ z ∈ T) at hFzero
  change ∀ x, (edgeSubsetGraph ends x).Connected → x ∉ T →
    η ≤ F x-expectedValueAfter P F x at hdrift
  let A : Set (BitString m) := {z | F z = 0}
  have hP : IsStochastic P := law.transition_stochastic fit
  have hA (z : BitString m) (hz : z ∉ A) : η ≤ driftAt P F z := by
    have hc : (edgeSubsetGraph ends z).Connected := by
      by_contra hn
      exact hz (show F z = 0 from if_neg (by intro h; exact hn h.1))
    exact hdrift z hc (fun ht => hz ((hFzero z hc).mpr ht))
  have hselected (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
      runtimeSup P T x ≤ ENNReal.ofReal (η⁻¹*F x) := by
    have hb := additiveDrift_runtimeSup_le P A F η hP hη hFnonneg (fun _ h => h) hA x
    have he : runtimeSup P A x = runtimeSup P T x := by
      unfold runtimeSup
      congr 1
      funext N
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected
        ends w hwR penalty hpenalty law A T (fun z hz => hFzero z hz) N x hx)
    rw [he] at hb
    exact hb
  have hm : 0 < m := by have hi := i.isLt; omega
  obtain ⟨wmax,hatt,hmax,henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun i => (hwR i).le) hm
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let R := if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1
  have hbudget : η⁻¹*F x ≤ R := by
    by_cases ht : C x ≤ C o+k
    · have hf : F x = 0 := (hFzero x hx.connected).mpr ⟨hx,ht⟩
      simp only [R,if_pos ht,hf,mul_zero,le_refl]
    · have hg : (k : ℝ) < C x-C o := by linarith only [lt_of_not_ge ht]
      have hsg : s ≤ C x-C o := integer_edgeCost_gap_ge_succ W x o k hg
      have hgpos : 0 < C x-C o := hs.trans_le hsg
      have hf : F x = f (C x-C o) := if_pos ⟨hx.connected,fun h => ht h.2⟩
      have hform : f (C x-C o) = 1+Real.log ((C x-C o)/s) := by
        by_cases hle : C x-C o ≤ s
        · have he : C x-C o = s := le_antisymm hle hsg
          simp [f,he,hs.ne']
        · exact if_neg hle
      have hB : C x-C o ≤ B := henvelope x hx o
      have hl := Real.log_le_log (div_pos hgpos hs) (div_le_div_of_nonneg_right hB hs.le)
      rw [hf,hform]
      change η⁻¹*(1+Real.log ((C x-C o)/s)) ≤ if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (inv_nonneg.mpr hη.le)
  have hsel := (hselected x hx.connected).trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨hraw,hphysical⟩ := edgeSubset_query_runtime_le_selected ends w penalty law T x
  refine ⟨hsel,hraw.trans hsel,?_⟩
  exact hphysical.trans (add_le_add hsel (le_refl (1 : ENNReal)))


/-- Actual standard-rate independent-bit integer threshold runtime at the source pair
coefficient on the justified calibration domain;physical initialization remains1. -/
theorem edgeSubset_independent_integer_threshold_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : k ≤ m-2) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            ((m : ℝ)^2/(1-p)^(m-2))*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal R+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  have hsingle : law.weight {i} = p*(1-p)^(m-1) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {i,j} = p^2*(1-p)^(m-2) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
  have hsp : 0 < law.weight {i} := by rw [hsingle]; exact mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)
  have hpp : 0 < law.weight {i,j} := by rw [hpair]; exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hmin : min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} := by
    rw [hsingle,hpair]
    exact independent_singleton_pair_min hm p hp0.le hhalf
  have hmass : law.weight {i} = law.weight {i,j}*((m : ℝ)-1) := by
    have he : p*((m : ℝ)-1) = 1-p := by
      dsimp only [p]
      field_simp
    rw [hsingle,hpair,show m-1 = (m-2)+1 by omega,pow_succ]
    rw [← he]
    ring
  have hks : s ≤ (m : ℝ)-1 := by
    have hn : k+2 ≤ m := by omega
    have hr : (k : ℝ)+2 ≤ m := by exact_mod_cast hn
    dsimp only [s]
    linarith only [hr]
  have hbalance : law.weight {i,j}*s ≤ law.weight {i} := by
    rw [hmass]
    exact mul_le_mul_of_nonneg_left hks (law.weight_nonneg _)
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      (law.weight {i}/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hcoeff : (law.weight {i,j})⁻¹ = (m : ℝ)^2/(1-p)^(m-2) := by
    rw [hpair]
    dsimp only [p]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_query_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  simpa only [heta,hcoeff] using hbounds x hx


/-- Actual standard-rate zero-to-two integer threshold runtime at the source pair
coefficient on the justified calibration domain;physical initialization remains1. -/
theorem edgeSubset_zeroToTwo_integer_threshold_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 4 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : (k+1)*(3*m-2) ≤ m*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal R+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0.le hp1.le
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  obtain ⟨hsingle,hpair,hmin⟩ := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min hm i j hij
  change law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) at hsingle
  change law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) at hpair
  change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
  have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
    (m := m) (by omega) p hp0.le hp1.le).2 hp0 hp1
  have hsp : 0 < law.weight {i} := hpositive {i} (by simp)
  have hpp : 0 < law.weight {i,j} := hpositive {i,j} (by simp)
  have hpoly : ((k : ℝ)+1)*(3*(m : ℝ)-2) ≤ (m : ℝ)*((m : ℝ)-1) := by
    have h3 : 2 ≤ 3*m := by omega
    have h1 : 1 ≤ m := by omega
    have hr : (((k+1)*(3*m-2) : ℕ) : ℝ) ≤ ((m*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h3,Nat.cast_sub h1,Nat.cast_ofNat,Nat.cast_one] using hr
  have hfrac : ((3*(m : ℝ)-2)/(m : ℝ)^3)*s ≤ ((m : ℝ)-1)/(m : ℝ)^2 := by
    have hr := div_le_div_of_nonneg_right hpoly (pow_nonneg hm0.le 3)
    have he : ((m : ℝ)*((m : ℝ)-1))/(m : ℝ)^3 = ((m : ℝ)-1)/(m : ℝ)^2 := by
      field_simp [hm0.ne']
    rw [he] at hr
    change ((3*(m : ℝ)-2)/(m : ℝ)^3)*((k : ℝ)+1) ≤ ((m : ℝ)-1)/(m : ℝ)^2
    calc
      _ = (((k : ℝ)+1)*(3*(m : ℝ)-2))/(m : ℝ)^3 := by ring
      _ ≤ _ := hr
  have hbalance : law.weight {i,j}*s ≤ law.weight {i} := by
    rw [hsingle,hpair]
    calc
      ((1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3))*s =
          (1-p)^(m-2)*(((3*(m : ℝ)-2)/(m : ℝ)^3)*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      (law.weight {i}/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hq : law.weight {i,j} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
      (m := m) (by omega) p hp0.le hp1.le).1 {i,j}
    change law.weight {i,j} = _ at h
    simpa only [Finset.card_pair hij,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_query_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  have h := hbounds x hx
  simp only [heta] at h
  simpa only [hq] using h


/-- Actual standard zero-to-two mutation in dimensions two and three has the
source pair-coefficient integer runtime for EVERY natural threshold. Tree support
is derived for every mask;physical evaluations retain initialization1. -/
theorem edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m) (hsmall : m ≤ 3)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal R+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hmR)
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p hp0.le hp1.le
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  have hq : law.weight {i,j} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).1 {i,j}
    change law.weight {i,j} = _ at h
    simpa only [Finset.card_pair hij,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  have hqpos : 0 < q := by
    rw [← hq]
    exact (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).2
      hp0 hp1 {i,j} ⟨i,by simp⟩
  have hP : IsStochastic P := law.transition_stochastic fit
  obtain ⟨o,ho,hopt,_hzero,_hthresholds⟩ :=
    edgeSubset_exists_connected_optimum_target_gaps ends w hwR hambient
  let G := fun z : BitString m => C z-C o
  let U := fun z : BitString m => if (edgeSubsetGraph ends z).IsTree ∧ (k : ℝ) < G z then G z else 0
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  have hstep (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) (M : MutationMask m) :
      (edgeSubsetGraph ends (selectedAfterMask fit z M)).IsTree :=
    edgeSubset_selected_tree_of_small_dimension ends hends hnoloop w hwR penalty hpenalty hsmall z hz M
  have hU : ∀ z, 0 ≤ U z := by
    intro z
    dsimp only [U]
    split_ifs with hz
    · exact (Nat.cast_nonneg k).trans hz.2.le
    · exact le_rfl
  have hactive (z : BitString m) (hp : 0 < U z) :
      (edgeSubsetGraph ends z).IsTree ∧ (k : ℝ) < G z := by
    by_contra hn
    have hz : U z = 0 := if_neg hn
    rw [hz] at hp
    exact lt_irrefl _ hp
  have hminimum : ∀ z, z ∉ realPotentialTarget U → s ≤ U z := by
    intro z hz
    have hact : (edgeSubsetGraph ends z).IsTree ∧ (k : ℝ) < G z := by
      by_contra hn
      exact hz (show U z = 0 from if_neg hn)
    rw [show U z = G z from if_pos hact]
    exact integer_edgeCost_gap_ge_succ W z o k hact.2
  have hUle (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : U z ≤ G z := by
    by_cases hact : (edgeSubsetGraph ends z).IsTree ∧ (k : ℝ) < G z
    · rw [show U z = G z from if_pos hact]
    · rw [show U z = 0 from if_neg hact]
      exact sub_nonneg.mpr (hopt z hz.connected)
  have hmult : HasMultiplicativeDriftLowerBound P U q := by
    intro z hp
    have hact := hactive z hp
    have he : expectedValueAfter P U z ≤ expectedValueAfter P G z := by
      unfold expectedValueAfter
      change (∑ y, pushforwardWeight law.weight (selectedAfterMask fit z) y*U y) ≤
        ∑ y, pushforwardWeight law.weight (selectedAfterMask fit z) y*G y
      rw [pushforwardWeight_expectation,pushforwardWeight_expectation]
      exact Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left
        (hUle _ (hstep z hact.1 M)) (law.weight_nonneg M))
    have hshift : expectedValueAfter P G z = expectedValueAfter P C z-C o := by
      unfold expectedValueAfter
      simp_rw [G,mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hP.2 z,one_mul]
    have hd := edgeSubset_tree_weight_drift_ge ends hends hnoloop z o hact.1 ho.connected
      w (fun i => (hwR i).le) penalty hpenalty law i j hij
    change law.weight {i,j}*G z ≤ C z-expectedValueAfter P C z at hd
    rw [hq] at hd
    have hg : G z-expectedValueAfter P G z = C z-expectedValueAfter P C z := by
      rw [hshift]
      dsimp only [G]
      ring
    rw [← hg] at hd
    change q*U z ≤ U z-expectedValueAfter P U z
    rw [show U z = G z from if_pos hact]
    linarith only [hd,he]
  have hagree (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) :
      z ∈ realPotentialTarget U ↔ z ∈ T := by
    change U z = 0 ↔ (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k
    by_cases hzk : G z ≤ (k : ℝ)
    · have hn : ¬ (k : ℝ) < G z := not_lt_of_ge hzk
      have huz : U z = 0 := if_neg (by exact fun h => hn h.2)
      have hc : C z ≤ C o+k := by dsimp only [G] at hzk; linarith only [hzk]
      exact ⟨fun _ => ⟨hz,hc⟩,fun _ => huz⟩
    · have hg : (k : ℝ) < G z := lt_of_not_ge hzk
      have hp : 0 < G z := lt_of_le_of_lt (Nat.cast_nonneg k) hg
      have huz : U z = G z := if_pos ⟨hz,hg⟩
      constructor
      · intro hzero
        rw [huz] at hzero
        exact False.elim ((ne_of_gt hp) hzero)
      · rintro ⟨_,hc⟩
        have hle : G z ≤ (k : ℝ) := by dsimp only [G]; linarith only [hc]
        exact False.elim (hzk hle)
  obtain ⟨wmax,hatt,hmax,henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun i => (hwR i).le) (by omega)
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let R := if C x ≤ C o+k then 0 else q⁻¹*(1+Real.log (B/s))
  have hcongr : runtimeSup P (realPotentialTarget U) x = runtimeSup P T x := by
    unfold runtimeSup
    congr 1
    funext N
    exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_support
      fit law (fun z => (edgeSubsetGraph ends z).IsTree) hstep _ _ hagree N x hx)
  have hb := multiplicativeDrift_runtimeSup_le P U q s hP hqpos hs hU hminimum hmult x
  rw [hcongr] at hb
  have hbudget : multiplicativeDriftRuntime q s U x ≤ R := by
    by_cases ht : C x ≤ C o+k
    · have huz : U x = 0 := (hagree x hx).mpr ⟨hx,ht⟩
      simp [multiplicativeDriftRuntime,additiveDriftRuntime,multiplicativeDriftPotential,huz,R,ht]
    · have hg : (k : ℝ) < G x := by dsimp only [G]; linarith only [lt_of_not_ge ht]
      have hgp : 0 < G x := lt_of_le_of_lt (Nat.cast_nonneg k) hg
      have hux : U x = G x := if_pos ⟨hx,hg⟩
      have hne : U x ≠ 0 := by rw [hux]; exact ne_of_gt hgp
      rw [multiplicativeDriftRuntime_eq_log_ratio U q s (ne_of_gt hs) x hne,hux]
      have hB : G x ≤ B := henvelope x hx o
      have hl := Real.log_le_log (div_pos hgp hs) (div_le_div_of_nonneg_right hB hs.le)
      change q⁻¹*(1+Real.log (G x/s)) ≤ if C x ≤ C o+k then 0 else q⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (inv_nonneg.mpr hqpos.le)
  have hsel := hb.trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨hraw,hphysical⟩ := edgeSubset_query_runtime_le_selected ends w penalty law T x
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1
  exact ⟨hsel,hraw.trans hsel,hphysical.trans (add_le_add hsel (le_refl (1 : ENNReal)))⟩


private theorem small_equal_count_pair_exchange {m : ℕ} (hm : m ≤ 3)
    (x o : BitString m) (hc : oneCount x = oneCount o) (hne : x ≠ o)
    (w : Fin m → ℝ) :
    ∃ i j : Fin m, i ≠ j ∧ mutateWithMask x {i,j} = o ∧
      (∑ t, if x t then w t else 0)-(∑ t, if o t then w t else 0) = w i-w j := by
  classical
  let A := Finset.univ.filter (fun t => x t = true)
  let B := Finset.univ.filter (fun t => o t = true)
  have hA : A.card = oneCount x := by simp only [A,Finset.card_filter,oneCount,bitValue]
  have hB : B.card = oneCount o := by simp only [B,Finset.card_filter,oneCount,bitValue]
  have hcard : A.card = B.card := by omega
  have hd : (A \ B).card = (B \ A).card := Finset.card_sdiff_comm hcard
  have hnon : (A \ B).Nonempty := by
    by_contra hn
    have hs : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    have he : A = B := Finset.eq_of_subset_of_card_le hs hcard.ge
    apply hne
    funext t
    have ht : x t = true ↔ o t = true := by
      simpa only [A,B,Finset.mem_filter,Finset.mem_univ,true_and] using
        (show t ∈ A ↔ t ∈ B by rw [he])
    cases hxt : x t <;> cases hot : o t <;> simp_all
  have hdisj : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hu).1
  have hle : (A \ B).card+(B \ A).card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hd1 : (A \ B).card = 1 := by have hp := hnon.card_pos; omega
  have he1 : (B \ A).card = 1 := hd.symm.trans hd1
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp he1
  have hiD : i ∈ A \ B := by rw [hi]; simp
  have hjD : j ∈ B \ A := by rw [hj]; simp
  have hix : x i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiD).1).2
  have hjo : o j = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjD).1).2
  have hio : o i = false := by
    have hn := (Finset.mem_sdiff.mp hiD).2
    cases h : o i <;> simp_all [B]
  have hjx : x j = false := by
    have hn := (Finset.mem_sdiff.mp hjD).2
    cases h : x j <;> simp_all [A]
  have hij : i ≠ j := by intro h; rw [h,hjx] at hix; contradiction
  have hother (t : Fin m) (hti : t ≠ i) (htj : t ≠ j) : x t = o t := by
    have hnD : t ∉ A \ B := by rw [hi]; simpa using hti
    have hnE : t ∉ B \ A := by rw [hj]; simpa using htj
    have htD : ¬ (x t = true ∧ ¬ o t = true) := by simpa [A,B] using hnD
    have htE : ¬ (o t = true ∧ ¬ x t = true) := by simpa [A,B] using hnE
    cases hxt : x t <;> cases hot : o t <;> simp_all
  refine ⟨i,j,hij,?_,?_⟩
  · funext t
    by_cases hti : t = i
    · subst t; simp [mutateWithMask,hix,hio]
    · by_cases htj : t = j
      · subst t; simp [mutateWithMask,hjx,hjo]
      · simp [mutateWithMask,hti,htj,hother t hti htj]
  · rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ t, ((if t = i then w i else 0)-(if t = j then w j else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases hti : t = i
        · subst t; simp [hix,hio,hij]
        · by_cases htj : t = j
          · subst t; simp [hjx,hjo,hti]
          · simp [hti,htj,hother t hti htj]
      _ = w i-w j := by rw [Finset.sum_sub_distrib]; simp

private theorem small_distinct_trees_vertex_card
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2) (hm : 2 ≤ m) (hsmall : m ≤ 3)
    (x o : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (ho : (edgeSubsetGraph ends o).IsTree) (hne : x ≠ o) : Nat.card V = 3 := by
  classical
  let A := edgeSubsetGraph ends (allOnes m)
  have he : A.edgeFinset.card = m := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card]
    change Nat.card (edgeSubsetGraph ends (allOnes m)).edgeSet = m
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,oneCount_allOnes]
  have hbound := A.card_edgeFinset_le_card_choose_two
  rw [he] at hbound
  have hv : 3 ≤ Fintype.card V := by
    by_contra h
    have hs : Fintype.card V ≤ 2 := by omega
    have hb := Nat.choose_le_choose 2 hs
    norm_num at hb
    omega
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hx).2
  have hd := (SimpleGraph.isTree_iff_connected_and_card.mp ho).2
  rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc hd
  have hcx := oneCount_le x
  have hco := oneCount_le o
  have hvN : 3 ≤ Nat.card V := by simpa only [Nat.card_eq_fintype_card] using hv
  by_contra hn
  have hxall : x = allOnes m := by
    apply (zeroCount_eq_zero_iff_allOnes x).mp
    have hz := oneCount_add_zeroCount x
    omega
  have hoall : o = allOnes m := by
    apply (zeroCount_eq_zero_iff_allOnes o).mp
    have hz := oneCount_add_zeroCount o
    omega
  exact hne (hxall.trans hoall.symm)

/-- Actual small-dimension zero-to-two integer threshold bound with physical
initialization absorbed on active starts;initial targets retain physical1. -/
theorem edgeSubset_zeroToTwo_small_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m) (hsmall : m ≤ 3)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hmR)
  have hp1 : p < 1 := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hmR).trans_lt (by norm_num)
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p hp0.le hp1.le
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  have hpair (a b : Fin m) (hab : a ≠ b) : law.weight {a,b} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).1 {a,b}
    change law.weight {a,b} = _ at h
    simpa only [Finset.card_pair hab,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  have hqpos : 0 < q := by
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨1,by omega⟩
    have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; norm_num [a,b] at hv
    rw [← hpair a b hab]
    exact (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities hm p hp0.le hp1.le).2
      hp0 hp1 {a,b} ⟨a,by simp⟩
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_zeroToTwo_small_integer_threshold_query_runtime_bound ends hends hnoloop W hw
      penalty hpenalty hm hsmall hambient k
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let I := fun z : BitString m => if (edgeSubsetGraph ends z).IsTree ∧ z ∉ T then (1 : ℝ) else 0
  let A : Set (BitString m) := {z | I z = 0}
  have hI (z : BitString m) : 0 ≤ I z ∧ I z ≤ 1 := by
    dsimp only [I]
    split_ifs <;> norm_num
  have hstep (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) (M : MutationMask m) :
      (edgeSubsetGraph ends (selectedAfterMask fit z M)).IsTree :=
    edgeSubset_selected_tree_of_small_dimension ends hends hnoloop w hwR penalty hpenalty hsmall z hz M
  have hcounts (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : oneCount z = oneCount o := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hz).2
    have hd := (SimpleGraph.isTree_iff_connected_and_card.mp ho).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc hd
    omega
  have hdrop (F : BitString m → ℝ) (z : BitString m) :
      (∑ M, law.weight M*(F z-F (selectedAfterMask fit z M))) = driftAt P F z := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit z) F
    change (∑ M, law.weight M*(F z-F (selectedAfterMask fit z M))) =
      F z-∑ y, pushforwardWeight law.weight (selectedAfterMask fit z) y*F y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hdrift (z : BitString m) (hz : z ∉ A) : q ≤ driftAt P I z := by
    have hact : (edgeSubsetGraph ends z).IsTree ∧ z ∉ T := by
      by_contra hn
      exact hz (show I z = 0 from if_neg hn)
    have hIz : I z = 1 := if_pos hact
    have hbad : C o+k < C z := lt_of_not_ge (fun h => hact.2 ⟨hact.1,h⟩)
    have hne : z ≠ o := by
      intro he
      rw [he] at hbad
      exact (not_lt_of_ge (le_add_of_nonneg_right (Nat.cast_nonneg k))) hbad
    obtain ⟨a,b,hab,htoggle,_hgap⟩ := small_equal_count_pair_exchange hsmall z o (hcounts z hact.1) hne w
    have hsuccess : selectedAfterMask fit z {a,b} ∈ T := by
      refine ⟨hstep z hact.1 _,?_⟩
      have h := (edgeSubset_pair_raw_query_target_iff_selected ends hends hnoloop w hwR
        penalty hpenalty z hact.1 (C o+k) hbad {a,b} (Finset.card_pair hab)).mpr
        (show (edgeSubsetGraph ends (mutateWithMask z {a,b})).IsTree ∧ C (mutateWithMask z {a,b}) ≤ C o+k by
          rw [htoggle]
          exact ⟨ho,le_add_of_nonneg_right (Nat.cast_nonneg k)⟩)
      exact h
    have hzero : I (selectedAfterMask fit z {a,b}) = 0 :=
      if_neg (fun h => h.2 hsuccess)
    have hnon (M : MutationMask m) : 0 ≤ law.weight M*(I z-I (selectedAfterMask fit z M)) :=
      mul_nonneg (law.weight_nonneg M) (by rw [hIz]; exact sub_nonneg.mpr (hI (selectedAfterMask fit z M)).2)
    rw [← hdrop I z]
    calc
      q = law.weight {a,b}*(I z-I (selectedAfterMask fit z {a,b})) := by rw [hpair a b hab,hIz,hzero]; ring
      _ ≤ _ := Finset.single_le_sum
        (fun M _ => hnon M) (Finset.mem_univ {a,b})
  have hselected (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree) :
      runtimeSup P T x ≤ ENNReal.ofReal q⁻¹ := by
    have hb := additiveDrift_runtimeSup_le P A I q (law.transition_stochastic fit) hqpos
      (fun z => (hI z).1) (fun _ hz => hz) hdrift x
    have he : runtimeSup P A x = runtimeSup P T x := by
      unfold runtimeSup
      congr 1
      funext N
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_support fit law
        (fun z => (edgeSubsetGraph ends z).IsTree) hstep A T
        (by intro z hz; by_cases ht : z ∈ T <;> simp [A,I,hz,ht]) N x hx)
    rw [he] at hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (by
      change q⁻¹*I x ≤ q⁻¹
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hI x).2 (inv_nonneg.mpr hqpos.le)))
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let s := (k : ℝ)+1
  let R := if C x ≤ C o+k then 0 else q⁻¹*(1+Real.log (B/s))
  obtain ⟨hsel,hraw,hphysical⟩ := hbounds x hx
  change runtimeSup P T x ≤ ENNReal.ofReal R at hsel
  change runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R at hraw
  change (∫⁻ path : ℕ → (BitString m × BitString m),
    transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1 at hphysical
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      if C x ≤ C o+k then 1 else ENNReal.ofReal R
  refine ⟨hsel,hraw,?_⟩
  by_cases ht : C x ≤ C o+k
  · have hR : R = 0 := if_pos ht
    rw [hR,ENNReal.ofReal_zero,zero_add] at hphysical
    simpa only [if_pos ht] using hphysical
  · have hne : x ≠ o := by
      intro he
      apply ht
      rw [he]
      exact le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hm3 : m = 3 := by
      by_contra hn
      have hm2 : m = 2 := by omega
      exact hne ((edgeSubset_tree_eq_allOnes_of_two ends hends hnoloop hm2 x hx).trans
        (edgeSubset_tree_eq_allOnes_of_two ends hends hnoloop hm2 o ho).symm)
    have hv := small_distinct_trees_vertex_card ends hends hnoloop hm hsmall x o hx ho hne
    obtain ⟨a,b,_hab,_htoggle,hgap⟩ := small_equal_count_pair_exchange hsmall x o (hcounts x hx) hne w
    have hadded : (1 : ℝ) ≤ w b := by
      have hW : (1 : ℤ) ≤ W b := by have h := hw b; omega
      change (1 : ℝ) ≤ (W b : ℝ)
      exact_mod_cast hW
    have hgaple : C x-C o ≤ wmax-1 := by
      change C x-C o = w a-w b at hgap
      linarith only [hgap,hmax a,hadded]
    have hs : 0 < s := by dsimp only [s]; positivity
    have hsg : s ≤ C x-C o := integer_edgeCost_gap_ge_succ W x o k (by linarith only [lt_of_not_ge ht])
    have hB : B = 2*wmax := by dsimp only [B]; rw [hv]; norm_num
    have hratio : (2 : ℝ) ≤ B/s := (le_div_iff₀ hs).mpr (by rw [hB]; linarith only [hsg,hgaple])
    have hq : q = (14 : ℝ)/81 := by norm_num [q,p,hm3]
    have hloghalf : (1 : ℝ)/2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have hlog : q ≤ Real.log (B/s) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hratio
      rw [hq]
      linarith only [h,hloghalf]
    have hbudget : q⁻¹+1 ≤ R := by
      change q⁻¹+1 ≤ if C x ≤ C o+k then 0 else q⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      calc
        q⁻¹+1 = q⁻¹*(1+q) := by rw [mul_add,mul_one,inv_mul_cancel₀ hqpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (inv_nonneg.mpr hqpos.le)
    have hsum : ENNReal.ofReal q⁻¹+1 = ENNReal.ofReal (q⁻¹+1) := by
      rw [ENNReal.ofReal_add (inv_nonneg.mpr hqpos.le) (by norm_num)]
      norm_num
    have hc := (edgeSubset_query_runtime_le_selected ends w penalty law T x).2
    have hb := hc.trans (add_le_add (hselected x hx) (le_refl (1 : ENNReal)))
    rw [hsum] at hb
    simpa only [if_neg ht] using hb.trans (ENNReal.ofReal_le_ofReal hbudget)


private theorem discrete_threshold_harmonic_certificate (s : ℕ) (hs : 0 < s) :
    let φ := fun n : ℕ => if n ≤ s then (n : ℝ)/(s : ℝ) else 1+harmonicReal n-harmonicReal s
    (∀ n, 0 ≤ φ n) ∧
      (∀ n j, s ≤ n → j ≤ n → (n : ℝ)-(j : ℝ) ≤ (n : ℝ)*(φ n-φ j)) ∧
      (∀ n j, n ≤ s → j ≤ n → φ n-φ j = ((n : ℝ)-(j : ℝ))/(s : ℝ)) ∧
      (∀ n, s ≤ n → φ n+Real.log (((s : ℝ)+1/2)/(s : ℝ)) ≤
        1+Real.log (((n : ℝ)+1/2)/(s : ℝ))) := by
  let φ := fun n : ℕ => if n ≤ s then (n : ℝ)/(s : ℝ) else 1+harmonicReal n-harmonicReal s
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hhigh (n : ℕ) (hn : s ≤ n) : φ n = 1+harmonicReal n-harmonicReal s := by
    by_cases hns : n ≤ s
    · have he : n = s := le_antisymm hns hn
      subst n
      simp [φ,hsR.ne']
    · exact if_neg hns
  change (∀ n, 0 ≤ φ n) ∧
    (∀ n j, s ≤ n → j ≤ n → (n : ℝ)-(j : ℝ) ≤ (n : ℝ)*(φ n-φ j)) ∧
    (∀ n j, n ≤ s → j ≤ n → φ n-φ j = ((n : ℝ)-(j : ℝ))/(s : ℝ)) ∧
    (∀ n, s ≤ n → φ n+Real.log (((s : ℝ)+1/2)/(s : ℝ)) ≤
      1+Real.log (((n : ℝ)+1/2)/(s : ℝ)))
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    by_cases hn : n ≤ s
    · simpa only [φ,if_pos hn] using div_nonneg (Nat.cast_nonneg n) hsR.le
    · rw [hhigh n (le_of_not_ge hn)]
      have h := harmonicReal_mono (le_of_not_ge hn)
      linarith only [h]
  · intro n j hn hj
    have hnR : (s : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hjs : s ≤ j
    · rw [hhigh n hn,hhigh j hjs]
      have h := harmonic_scaled_drop hj
      nlinarith only [h]
    · have hjs' : j ≤ s := le_of_not_ge hjs
      have hjR : (j : ℝ) ≤ s := by exact_mod_cast hjs'
      rw [hhigh n hn,show φ j = (j : ℝ)/(s : ℝ) from if_pos hjs']
      have h := harmonic_scaled_drop hn
      have hnon : 0 ≤ 1-(j : ℝ)/(s : ℝ) := sub_nonneg.mpr ((div_le_one hsR).mpr hjR)
      have hp := mul_le_mul_of_nonneg_right hnR hnon
      have he : (s : ℝ)*(1-(j : ℝ)/(s : ℝ)) = (s : ℝ)-(j : ℝ) := by field_simp
      rw [he] at hp
      nlinarith only [h,hp]
  · intro n j hn hj
    rw [show φ n = (n : ℝ)/(s : ℝ) from if_pos hn,
      show φ j = (j : ℝ)/(s : ℝ) from if_pos (hj.trans hn)]
    exact (sub_div _ _ _).symm
  · let Q := fun t : ℕ => harmonicReal t-Real.log ((t : ℝ)+1/2)
    have hQstep (t : ℕ) : Q (t+1) ≤ Q t := by
      let a : ℝ := (t : ℝ)+1/2
      have ha : 0 < a := by dsimp only [a]; positivity
      have ha0 : (t : ℝ)+1/2 ≠ 0 := by positivity
      have ht1 : (t : ℝ)+1 ≠ 0 := by positivity
      have hden : 0 < a⁻¹+2 := by positivity
      have hfrac : 2*a⁻¹/(a⁻¹+2) = ((t : ℝ)+1)⁻¹ := by
        apply (div_eq_iff hden.ne').2
        dsimp only [a]
        field_simp [ha0,ht1]
        ring
      have harg : 1+a⁻¹ = (((t : ℝ)+1)+1/2)/a := by
        apply (eq_div_iff ha.ne').2
        dsimp only [a]
        field_simp [ha0]
        ring
      have hlog : 2*a⁻¹/(a⁻¹+2) ≤ Real.log (1+a⁻¹) :=
        Real.le_log_one_add_of_nonneg (inv_nonneg.mpr ha.le)
      rw [hfrac,harg,Real.log_div (by positivity) ha.ne'] at hlog
      dsimp only [a] at hlog
      have hsucc : harmonicReal (t+1) = harmonicReal t+((t : ℝ)+1)⁻¹ := by
        simp [harmonicReal,harmonic_succ]
      dsimp only [Q]
      rw [hsucc,Nat.cast_add,Nat.cast_one]
      linarith only [hlog]
    have hQanti : Antitone Q := antitone_nat_of_succ_le hQstep
    intro n hn
    have h := hQanti hn
    dsimp only [Q] at h
    rw [hhigh n hn,Real.log_div (by positivity) hsR.ne',Real.log_div (by positivity) hsR.ne']
    linarith only [h]

private theorem threshold_rate_startup_margin {m : ℕ}
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (s : ℝ) (hs : 0 < s) :
    let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
    η*(2*s+1) ≤ 1 ∧ η ≤ Real.log ((s+1/2)/s) := by
  classical
  let a : MutationMask m := {i}
  let b : MutationMask m := {j}
  let c : MutationMask m := {i,j}
  let η := min (min (law.weight a) (law.weight c)) (law.weight a/s)
  have hab : a ≠ b := by intro h; exact hij (Finset.singleton_injective h)
  have hac : a ≠ c := by
    intro h
    have hc := congrArg Finset.card h
    simp only [a,c,Finset.card_singleton,Finset.card_pair hij] at hc
    omega
  have hbc : b ≠ c := by
    intro h
    have hc := congrArg Finset.card h
    simp only [b,c,Finset.card_singleton,Finset.card_pair hij] at hc
    omega
  have hba : law.weight b = law.weight a := law.card_invariant (by simp only [a,b,Finset.card_singleton])
  have hmass : 2*law.weight a+law.weight c ≤ 1 := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a,b,c} : Finset (MutationMask m))) (fun M _ _ => law.weight_nonneg M)
    rw [law.weight_sum] at hsum
    have he : (∑ M ∈ ({a,b,c} : Finset (MutationMask m)), law.weight M) =
        law.weight a+law.weight b+law.weight c := by simp [hab,hac,hbc,add_assoc]
    rw [he,hba] at hsum
    linarith only [hsum]
  have hes : η*s ≤ law.weight a := (le_div_iff₀ hs).mp (min_le_right _ _)
  have hep : η ≤ law.weight c := (min_le_left _ _).trans (min_le_right _ _)
  have hcap : η*(2*s+1) ≤ 1 := by nlinarith only [hes,hep,hmass]
  have hd : 0 < 2*s+1 := by linarith only [hs]
  have hel : η ≤ 1/(2*s+1) := (le_div_iff₀ hd).mpr hcap
  have hhalf : 0 < s+(1/2 : ℝ) := by linarith only [hs]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hhalf hs)
  have hid : 1-((s+(1/2 : ℝ))/s)⁻¹ = 1/(2*s+1) := by
    rw [inv_div]
    field_simp [hs.ne',hhalf.ne',hd.ne']
    ring
  rw [hid] at hlog
  exact ⟨hcap,hel.trans hlog⟩

/-- Actual integer threshold runtime with harmonic initialization absorption.
The generic two-regime rate is derived from the actual law;initial targets keep
physical1 and active starts use the source-shaped budget without external+1. -/
theorem edgeSubset_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let I := fun z : BitString m => ∑ i, if z i then W i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let S := k+1
  let s := (k : ℝ)+1
  let δ := min (law.weight {i}) (law.weight {i,j})
  let η := min δ (law.weight {i}/s)
  let φ := fun n : ℕ => if n ≤ S then (n : ℝ)/(S : ℝ) else 1+harmonicReal n-harmonicReal S
  have hsN : 0 < S := by dsimp only [S]; omega
  have hs : 0 < s := by dsimp only [s]; positivity
  have hScast : (S : ℝ) = s := by simp only [S,Nat.cast_add,Nat.cast_one,s]
  have hη : 0 < η := lt_min (lt_min hsingle hpair) (div_pos hsingle hs)
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ := edgeSubset_integer_threshold_query_runtime_bound
    ends hends hnoloop W hw penalty hpenalty law i j hij hsingle hpair hambient k
  let N := fun z : BitString m => (I z-I o).toNat
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let A : Set (BitString m) := {z | z ∈ T ∨ ¬ (edgeSubsetGraph ends z).Connected}
  let F := fun z : BitString m => if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then φ (N z) else 0
  have hIcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : z i = true <;> simp [hz]
  have hNcast (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      (N z : ℝ) = C z-C o := by
    have hI : 0 ≤ I z-I o := by
      have hR : (0 : ℝ) ≤ ((I z-I o : ℤ) : ℝ) := by
        rw [Int.cast_sub,hIcast z,hIcast o]
        exact sub_nonneg.mpr (hopt z hz)
      exact_mod_cast hR
    have he := Int.toNat_of_nonneg hI
    have hr := congrArg (fun t : ℤ => (t : ℝ)) he
    simpa only [Int.cast_natCast,Int.cast_sub,hIcast] using hr
  obtain ⟨hfnonneg,hscale,hlow,hshift⟩ := discrete_threshold_harmonic_certificate S hsN
  change ∀ n, 0 ≤ φ n at hfnonneg
  have hFactive (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) (ht : z ∉ T) :
      F z = φ (N z) := if_pos ⟨hz,ht⟩
  have hclip (z : BitString m) : F z ≤ φ (N z) := by
    dsimp only [F]
    split_ifs
    · exact le_rfl
    · exact hfnonneg _
  have hFnonneg (z : BitString m) : 0 ≤ F z := by
    dsimp only [F]
    split_ifs
    · exact hfnonneg _
    · exact le_rfl
  have hzero (z : BitString m) (hz : z ∈ A) : F z = 0 := by
    change z ∈ T ∨ ¬ (edgeSubsetGraph ends z).Connected at hz
    exact if_neg (by intro h; rcases hz with ht | hc; exact h.2 ht; exact hc h.1)
  have hexp (x : BitString m) (H : BitString m → ℝ) : H x-expectedValueAfter P H x =
      ∑ M, law.weight M*(H x-H (selectedAfterMask fit x M)) := by
    change H x-(∑ z, pushforwardWeight law.weight (selectedAfterMask fit x) z*H z) = _
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hdrift (x : BitString m) (ha : x ∉ A) : η ≤ driftAt P F x := by
    have hx : (edgeSubsetGraph ends x).Connected := by
      by_contra hn
      exact ha (Or.inr hn)
    have hb : x ∉ T := fun ht => ha (Or.inl ht)
    let next := selectedAfterMask fit x
    have hnext (M : MutationMask m) :
        (edgeSubsetGraph ends (next M)).Connected ∧ C (next M) ≤ C x :=
      edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le) penalty hpenalty x hx M
    have hNle (M : MutationMask m) : N (next M) ≤ N x := by
      have hR : (N (next M) : ℝ) ≤ N x := by
        rw [hNcast _ (hnext M).1,hNcast x hx]
        exact sub_le_sub_right (hnext M).2 _
      exact_mod_cast hR
    change η ≤ F x-expectedValueAfter P F x
    rw [hexp x F]
    by_cases hhigh : S ≤ N x
    · have hnpos : (0 : ℝ) < N x := by exact_mod_cast (lt_of_lt_of_le hsN hhigh)
      have hpoint (M : MutationMask m) :
          C x-C (next M) ≤ (N x : ℝ)*(F x-F (next M)) := by
        have h := hscale (N x) (N (next M)) hhigh (hNle M)
        change (N x : ℝ)-(N (next M) : ℝ) ≤ (N x : ℝ)*(φ (N x)-φ (N (next M))) at h
        have hc := hclip (next M)
        rw [hFactive x hx hb]
        have he : (N x : ℝ)-(N (next M) : ℝ) = C x-C (next M) := by
          rw [hNcast x hx,hNcast _ (hnext M).1]
          ring
        rw [he] at h
        nlinarith only [h,hc,hnpos]
      have hcost := edgeSubset_connected_weight_drift_ge ends hends hnoloop x o hx ho.connected
        w hwR penalty hpenalty law i j hij
      change δ*(C x-C o) ≤ C x-expectedValueAfter P C x at hcost
      rw [← hNcast x hx,hexp x C] at hcost
      have hsum : δ*(N x : ℝ) ≤ (N x : ℝ)*∑ M, law.weight M*(F x-F (next M)) := by
        calc
          δ*(N x : ℝ) ≤ ∑ M, law.weight M*(C x-C (next M)) := hcost
          _ ≤ ∑ M, law.weight M*((N x : ℝ)*(F x-F (next M))) :=
            Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
          _ = (N x : ℝ)*∑ M, law.weight M*(F x-F (next M)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro M _
            ring
      have hd : δ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
        (mul_le_mul_iff_right₀ hnpos).mp (by simpa only [mul_comm δ (N x : ℝ)] using hsum)
      exact (min_le_left _ _).trans hd
    · have hnlow : N x ≤ k := by dsimp only [S] at hhigh; omega
      have hgap : C x-C o ≤ (k : ℝ) := by
        rw [← hNcast x hx]
        exact_mod_cast hnlow
      have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
        intro hc
        exact hb ⟨⟨hx,hc⟩,by linarith only [hgap]⟩
      have hpoint (M : MutationMask m) : (C x-C (next M))/s ≤ F x-F (next M) := by
        have h := hlow (N x) (N (next M)) (le_of_not_ge hhigh) (hNle M)
        change φ (N x)-φ (N (next M)) = ((N x : ℝ)-(N (next M) : ℝ))/(S : ℝ) at h
        rw [hScast,hNcast x hx,hNcast _ (hnext M).1] at h
        have hc := hclip (next M)
        rw [hFactive x hx hb]
        have he : ((C x-C o)-(C (next M)-C o))/s = (C x-C (next M))/s := by ring
        rw [he] at h
        linarith only [h,hc]
      have hcost := edgeSubset_cyclic_integer_weight_drift_ge_singleton ends W hw penalty hpenalty law i x hx hcycle
      change law.weight {i} ≤ C x-expectedValueAfter P C x at hcost
      rw [hexp x C] at hcost
      have hsum : law.weight {i}/s ≤ ∑ M, law.weight M*(F x-F (next M)) := by
        calc
          law.weight {i}/s ≤ (∑ M, law.weight M*(C x-C (next M)))/s := div_le_div_of_nonneg_right hcost hs.le
          _ = ∑ M, law.weight M*((C x-C (next M))/s) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro M _
            ring
          _ ≤ _ := Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
      exact (min_le_right _ _).trans hsum
  have hselected (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
      runtimeSup P T x ≤ ENNReal.ofReal (η⁻¹*F x) := by
    have hb := additiveDrift_runtimeSup_le P A F η (law.transition_stochastic fit) hη hFnonneg hzero hdrift x
    have he : runtimeSup P A x = runtimeSup P T x := by
      unfold runtimeSup
      congr 1
      funext n
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected ends w hwR penalty hpenalty law
        A T (by intro z hz; simp [A,hz]) n x hx)
    rw [he] at hb
    exact hb
  obtain ⟨_hcap,hmargin⟩ := threshold_rate_startup_margin law i j hij s hs
  change η ≤ Real.log ((s+1/2)/s) at hmargin
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let R := if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
  obtain ⟨hsel,hraw,hphysical⟩ := hbounds x hx
  change runtimeSup P T x ≤ ENNReal.ofReal R at hsel
  change runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R at hraw
  change (∫⁻ path : ℕ → (BitString m × BitString m),
    transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1 at hphysical
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      if C x ≤ C o+k then 1 else ENNReal.ofReal R
  refine ⟨hsel,hraw,?_⟩
  by_cases ht : C x ≤ C o+k
  · have hR : R = 0 := if_pos ht
    rw [hR,ENNReal.ofReal_zero,zero_add] at hphysical
    simpa only [if_pos ht] using hphysical
  · have hsg : S ≤ N x := by
      have h := integer_edgeCost_gap_ge_succ W x o k (by linarith only [lt_of_not_ge ht])
      rw [← hNcast x hx.connected] at h
      change s ≤ (N x : ℝ) at h
      rw [← hScast] at h
      exact_mod_cast h
    have hcost : C x ≤ B := edgeSubset_tree_cost_le_wmax ends hends hnoloop w wmax hmax x hx
    have hoptone : (1 : ℝ) ≤ C o := edgeSubset_integer_tree_cost_one_le ends hends hnoloop W hw i o ho
    have hB : (N x : ℝ)+1 ≤ B := by rw [hNcast x hx.connected]; linarith only [hcost,hoptone]
    have hshiftN := hshift (N x) hsg
    change φ (N x)+Real.log (((S : ℝ)+1/2)/(S : ℝ)) ≤ 1+Real.log (((N x : ℝ)+1/2)/(S : ℝ)) at hshiftN
    rw [hScast] at hshiftN
    have hlog := Real.log_le_log (div_pos (by positivity : (0 : ℝ) < (N x : ℝ)+1/2) hs)
      (div_le_div_of_nonneg_right (by linarith only [hB] : (N x : ℝ)+1/2 ≤ B) hs.le)
    have hbudget : F x+η ≤ 1+Real.log (B/s) := by
      rw [hFactive x hx.connected (fun h => ht h.2)]
      linarith only [hshiftN,hmargin,hlog]
    have hform : η⁻¹*F x+1 ≤ R := by
      change η⁻¹*F x+1 ≤ if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      calc
        η⁻¹*F x+1 = η⁻¹*(F x+η) := by rw [mul_add,inv_mul_cancel₀ hη.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hη.le)
    have hsum : ENNReal.ofReal (η⁻¹*F x)+1 = ENNReal.ofReal (η⁻¹*F x+1) := by
      rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hη.le) (hFnonneg x)) (by norm_num)]
      norm_num
    have hc := (edgeSubset_query_runtime_le_selected ends w penalty law T x).2
    have hb := hc.trans (add_le_add (hselected x hx.connected) (le_refl (1 : ENNReal)))
    rw [hsum] at hb
    simpa only [if_neg ht] using hb.trans (ENNReal.ofReal_le_ofReal hform)


/-- Actual named-law integer threshold source coefficient and physical count
on the verified calibration domain;initial targets retain physical1. -/
theorem edgeSubset_independent_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 2 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : k ≤ m-2) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            ((m : ℝ)^2/(1-p)^(m-2))*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  have hsingle : law.weight {i} = p*(1-p)^(m-1) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {i,j} = p^2*(1-p)^(m-2) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
  have hsp : 0 < law.weight {i} := by rw [hsingle]; exact mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)
  have hpp : 0 < law.weight {i,j} := by rw [hpair]; exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hmin : min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} := by
    rw [hsingle,hpair]
    exact independent_singleton_pair_min hm p hp0.le hhalf
  have hmass : law.weight {i} = law.weight {i,j}*((m : ℝ)-1) := by
    have he : p*((m : ℝ)-1) = 1-p := by
      dsimp only [p]
      field_simp
    rw [hsingle,hpair,show m-1 = (m-2)+1 by omega,pow_succ]
    rw [← he]
    ring
  have hks : s ≤ (m : ℝ)-1 := by
    have hn : k+2 ≤ m := by omega
    have hr : (k : ℝ)+2 ≤ m := by exact_mod_cast hn
    dsimp only [s]
    linarith only [hr]
  have hbalance : law.weight {i,j}*s ≤ law.weight {i} := by
    rw [hmass]
    exact mul_le_mul_of_nonneg_left hks (law.weight_nonneg _)
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      (law.weight {i}/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hcoeff : (law.weight {i,j})⁻¹ = (m : ℝ)^2/(1-p)^(m-2) := by
    rw [hpair]
    dsimp only [p]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  simpa only [heta,hcoeff] using hbounds x hx


/-- Actual named-law integer threshold source coefficient and physical count
on the verified calibration domain;initial targets retain physical1. -/
theorem edgeSubset_zeroToTwo_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 4 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : (k+1)*(3*m-2) ≤ m*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0.le hp1.le
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  obtain ⟨hsingle,hpair,hmin⟩ := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min hm i j hij
  change law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) at hsingle
  change law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) at hpair
  change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
  have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
    (m := m) (by omega) p hp0.le hp1.le).2 hp0 hp1
  have hsp : 0 < law.weight {i} := hpositive {i} (by simp)
  have hpp : 0 < law.weight {i,j} := hpositive {i,j} (by simp)
  have hpoly : ((k : ℝ)+1)*(3*(m : ℝ)-2) ≤ (m : ℝ)*((m : ℝ)-1) := by
    have h3 : 2 ≤ 3*m := by omega
    have h1 : 1 ≤ m := by omega
    have hr : (((k+1)*(3*m-2) : ℕ) : ℝ) ≤ ((m*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h3,Nat.cast_sub h1,Nat.cast_ofNat,Nat.cast_one] using hr
  have hfrac : ((3*(m : ℝ)-2)/(m : ℝ)^3)*s ≤ ((m : ℝ)-1)/(m : ℝ)^2 := by
    have hr := div_le_div_of_nonneg_right hpoly (pow_nonneg hm0.le 3)
    have he : ((m : ℝ)*((m : ℝ)-1))/(m : ℝ)^3 = ((m : ℝ)-1)/(m : ℝ)^2 := by
      field_simp [hm0.ne']
    rw [he] at hr
    change ((3*(m : ℝ)-2)/(m : ℝ)^3)*((k : ℝ)+1) ≤ ((m : ℝ)-1)/(m : ℝ)^2
    calc
      _ = (((k : ℝ)+1)*(3*(m : ℝ)-2))/(m : ℝ)^3 := by ring
      _ ≤ _ := hr
  have hbalance : law.weight {i,j}*s ≤ law.weight {i} := by
    rw [hsingle,hpair]
    calc
      ((1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3))*s =
          (1-p)^(m-2)*(((3*(m : ℝ)-2)/(m : ℝ)^3)*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      (law.weight {i}/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hq : law.weight {i,j} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
      (m := m) (by omega) p hp0.le hp1.le).1 {i,j}
    change law.weight {i,j} = _ at h
    simpa only [Finset.card_pair hij,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_threshold_physical_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  have h := hbounds x hx
  simp only [heta] at h
  simpa only [hq] using h


private theorem positive_return_le_first_hit
    {α : Type*} (R T : Set α)
    [DecidablePred (fun z => z ∈ R)] [DecidablePred (fun z => z ∈ T)]
    (hsub : T ⊆ R) (x : α) (hx : x ∉ T) (path : ℕ → α) :
    1+transitionTrajectoryFirstHittingTime R (path 1) (transitionTrajectoryShift path) ≤
      transitionTrajectoryFirstHittingTime T x path := by
  classical
  by_cases h : ∃ k, transitionTrajectoryState x path k ∈ T
  · let k := Nat.find h
    have hhit : transitionTrajectoryState x path k ∈ T := Nat.find_spec h
    have hk0 : k ≠ 0 := by
      intro he
      rw [he,transitionTrajectoryState_zero] at hhit
      exact hx hhit
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hrhit : transitionTrajectoryState (path 1) (transitionTrajectoryShift path) (k-1) ∈ R := by
      rw [transitionTrajectoryState_shift x path (k-1),Nat.sub_add_cancel hk1]
      exact hsub hhit
    have hr : ∃ j, transitionTrajectoryState (path 1) (transitionTrajectoryShift path) j ∈ R := ⟨k-1,hrhit⟩
    have hmin : Nat.find hr ≤ k-1 := Nat.find_min' hr hrhit
    have hnat : 1+Nat.find hr ≤ k := by omega
    have hreal : (1 : ℝ)+(Nat.find hr : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    have hleft : transitionTrajectoryFirstHittingTime R (path 1) (transitionTrajectoryShift path) =
        ENNReal.ofReal (Nat.find hr : ℝ) := by
      unfold transitionTrajectoryFirstHittingTime
      rw [dif_pos hr]
    have hright : transitionTrajectoryFirstHittingTime T x path = ENNReal.ofReal (k : ℝ) := by
      unfold transitionTrajectoryFirstHittingTime
      rw [dif_pos h]
    rw [hleft,hright]
    calc
      1+ENNReal.ofReal (Nat.find hr : ℝ) = ENNReal.ofReal (1+(Nat.find hr : ℝ)) := by
        rw [ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _),ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal hreal
  · have hright : transitionTrajectoryFirstHittingTime T x path = ⊤ := by
      unfold transitionTrajectoryFirstHittingTime
      rw [dif_neg h]
    rw [hright]
    exact le_top

private theorem measurable_positive_return
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (R : Set α) [DecidablePred (fun z => z ∈ R)] :
    Measurable (fun path : ℕ → α => 1+
      transitionTrajectoryFirstHittingTime R (path 1) (transitionTrajectoryShift path)) := by
  classical
  have hshift : Measurable (transitionTrajectoryShift : (ℕ → α) → ℕ → α) :=
    measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))
  have heq : (fun path : ℕ → α =>
      transitionTrajectoryFirstHittingTime R (path 1) (transitionTrajectoryShift path)) =
      (fun path => ∑ a : α, if path 1 = a then
        transitionTrajectoryFirstHittingTime R a (transitionTrajectoryShift path) else 0) := by
    funext path
    symm
    rw [Finset.sum_eq_single (path 1)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  have hm : Measurable (fun path : ℕ → α => ∑ a : α, if path 1 = a then
      transitionTrajectoryFirstHittingTime R a (transitionTrajectoryShift path) else 0) := by
    apply Finset.measurable_sum Finset.univ
    intro a _
    have hevent : MeasurableSet {p : ℕ → α | p 1 = a} := by
      exact (measurableSet_singleton a).preimage
        (measurable_pi_apply 1 : Measurable (fun p : ℕ → α => p 1))
    exact ((measurable_transitionTrajectoryFirstHittingTime R a).comp hshift).piecewise hevent measurable_const
  have hm0 : Measurable (fun path : ℕ → α =>
      transitionTrajectoryFirstHittingTime R (path 1) (transitionTrajectoryShift path)) := by
    rw [heq]
    exact hm
  exact hm0.const_add (1 : ENNReal)

/-- Actual first positive TREE-return certificate on bad-tree starts. The
shift offset counts a selected transition,not the initial fitness evaluation.
Measurability,selected-target domination,finite mean and ae return are derived;
no dense excursion-charge or moment assumption is supplied. -/
theorem edgeSubset_exists_positive_tree_return_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
    let σ := fun path : ℕ → BitString m => 1+
      transitionTrajectoryFirstHittingTime {z | (edgeSubsetGraph ends z).IsTree}
        (path 1) (transitionTrajectoryShift path)
    Measurable σ ∧
      ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
        (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
        ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
          ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree → C o+k < C x →
            let K := η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
            (∀ path : ℕ → BitString m, 1 ≤ σ path ∧ σ path ≤
              transitionTrajectoryFirstHittingTime
                {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x path) ∧
            (∫⁻ path : ℕ → BitString m, σ path
              ∂transitionTrajectoryMeasure P (law.transition_stochastic (edgeSubsetFitness ends w penalty)) x) ≤
                ENNReal.ofReal K ∧
            (∀ᵐ path : ℕ → BitString m
              ∂transitionTrajectoryMeasure P (law.transition_stochastic (edgeSubsetFitness ends w penalty)) x,
                σ path < ⊤) := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let s := (k : ℝ)+1
  let η := min (min (law.weight {i}) (law.weight {i,j})) (law.weight {i}/s)
  let U : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let σ := fun path : ℕ → BitString m => 1+
    transitionTrajectoryFirstHittingTime U (path 1) (transitionTrajectoryShift path)
  have hmeas : Measurable σ := measurable_positive_return U
  refine ⟨hmeas,?_⟩
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ := edgeSubset_integer_threshold_query_runtime_bound
    ends hends hnoloop W hw penalty hpenalty law i j hij hsingle hpair hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx hbad
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let K := η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
  let μ := transitionTrajectoryMeasure P (law.transition_stochastic fit) x
  have hdom (path : ℕ → BitString m) : σ path ≤ transitionTrajectoryFirstHittingTime T x path :=
    positive_return_le_first_hit U T (fun _ hz => hz.1) x (fun h => (not_le_of_gt hbad) h.2) path
  have hge (path : ℕ → BitString m) : 1 ≤ σ path := by
    change (1 : ENNReal) ≤ 1+transitionTrajectoryFirstHittingTime U (path 1) (transitionTrajectoryShift path)
    exact le_add_of_nonneg_right bot_le
  have hselected := (hbounds x hx).1
  change runtimeSup P T x ≤ ENNReal.ofReal (if C x ≤ C o+k then 0 else K) at hselected
  rw [if_neg (not_le_of_gt hbad)] at hselected
  have hclock : (∫⁻ path : ℕ → BitString m, σ path ∂μ) ≤ runtimeSup P T x := by
    rw [runtimeSup_eq_lintegral_transitionTrajectoryFirstHittingTime P T (law.transition_stochastic fit) x]
    exact lintegral_mono hdom
  have hmean : (∫⁻ path : ℕ → BitString m, σ path ∂μ) ≤ ENNReal.ofReal K := hclock.trans hselected
  have hfinite : (∫⁻ path : ℕ → BitString m, σ path ∂μ) ≠ ⊤ :=
    ne_of_lt (hmean.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨(fun path => ⟨hge path,hdom path⟩),hmean,ae_lt_top hmeas hfinite⟩


/-- Actual zero-to-two TREE Bellman surplus dominates independent bits for
any SHARED continuation agreeing with the literal threshold-log tree boundary.
The intrinsic optimizer,pair-tree invariant and pair progress are derived.
This does not compare law-specific cyclic continuation values or prove a runtime. -/
theorem edgeSubset_exists_zeroToTwo_tree_operator_surplus
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let fit := edgeSubsetFitness ends w penalty
    let L := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1
    let Z := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p hp0 hp1
    let qi := p^2*(1-p)^(m-2)
    let qz := qi+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ (k : ℕ) (x : BitString m), (edgeSubsetGraph ends x).IsTree → C o+k < C x →
        ∀ U : BitString m → ℝ,
          (∀ z, (edgeSubsetGraph ends z).IsTree →
            U z = if C z ≤ C o+k then 0 else 1+Real.log ((C z-C o)/((k : ℝ)+1))) →
          driftAt (L.transition fit) U x-qi ≤ driftAt (Z.transition fit) U x-qz := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let L := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1
  let Q := StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm
  let Z := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw hm p hp0 hp1
  let a := (1-p)^m
  let u : ℝ := 2/((m : ℝ)*((m : ℝ)-1))
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt⟩ := edgeSubset_exists_minimum_connected_tree ends w hwR hambient
  refine ⟨o,ho,hopt,?_⟩
  intro k x hx hbad U hU
  let s : ℝ := (k : ℝ)+1
  let G := fun z => C z-C o
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  let next := selectedAfterMask fit x
  have hs : 0 < s := by dsimp only [s]; positivity
  obtain ⟨hfnonneg,_hfmono,hscale⟩ := edgeSubset_thresholdPotential_scalar s hs
  have hfhigh (g : ℝ) (hg : s ≤ g) : f g = 1+Real.log (g/s) := by
    by_cases h : g ≤ s
    · have he : g = s := le_antisymm h hg
      subst g
      simp [f,hs.ne']
    · exact if_neg h
  have hsg : s ≤ G x := integer_edgeCost_gap_ge_succ W x o k
    (by linarith only [hbad])
  have hgpos : 0 < G x := hs.trans_le hsg
  have hUx : U x = f (G x) := by
    rw [hU x hx,if_neg (not_le_of_gt hbad),hfhigh _ hsg]
  have hUle (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : U z ≤ f (G z) := by
    rw [hU z hz]
    change (if C z ≤ C o+k then 0 else 1+Real.log (G z/s)) ≤ f (G z)
    by_cases ht : C z ≤ C o+k
    · rw [if_pos ht]
      exact hfnonneg _ (sub_nonneg.mpr (hopt z hz.connected))
    · rw [if_neg ht,hfhigh _ (integer_edgeCost_gap_ge_succ W z o k
        (by linarith only [lt_of_not_ge ht]))]
  have hdrop (law : StaticUnaryUnbiasedMutation m) (H : BitString m → ℝ) :
      (∑ M, law.weight M*(H x-H (next M))) = driftAt (law.transition fit) H x := by
    change (∑ M, law.weight M*(H x-H (next M))) =
      H x-∑ y, pushforwardWeight law.weight next y*H y
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hpoint (M : MutationMask m) :
      Q.weight M*(C x-C (next M)) ≤ G x*(Q.weight M*(U x-U (next M))) := by
    by_cases hM : M.card = 2
    · have ht : (edgeSubsetGraph ends (next M)).IsTree :=
        edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop w hwR
          penalty hpenalty x hx M (Or.inr hM)
      have hc := edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le)
        penalty hpenalty x hx.connected M
      have h := hscale (G x) (G (next M)) hsg
        (sub_nonneg.mpr (hopt _ hc.1)) (sub_le_sub_right hc.2 _)
      have hclip := hUle (next M) ht
      change G x-G (next M) ≤ G x*(f (G x)-f (G (next M))) at h
      have hg : C x-C (next M) ≤ G x*(U x-U (next M)) := by
        rw [hUx]
        have hecost : C x-C (next M) = G x-G (next M) := by dsimp only [G]; ring
        rw [hecost]
        nlinarith only [h,hclip,hgpos]
      have hm := mul_le_mul_of_nonneg_left hg (Q.weight_nonneg M)
      nlinarith only [hm]
    · have hz : Q.weight M = 0 := by
        change (StaticUnaryUnbiasedMutation.uniformTwoBitLaw hm).weight M = 0
        rw [StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight,if_neg hM]
      simp [hz]
  have hsum : driftAt (Q.transition fit) C x ≤ G x*driftAt (Q.transition fit) U x := by
    rw [← hdrop Q C,← hdrop Q U,Finset.mul_sum]
    exact Finset.sum_le_sum (fun M _ => hpoint M)
  have hcost := edgeSubset_twoBit_weight_drift_ge ends hends hnoloop x o hx ho.connected
    w (fun i => (hwR i).le) penalty hpenalty hm
  change u*G x ≤ driftAt (Q.transition fit) C x at hcost
  have hpair : u ≤ driftAt (Q.transition fit) U x := by
    exact le_of_mul_le_mul_left (by simpa only [mul_comm u (G x)] using hcost.trans hsum) hgpos
  have he (M : MutationMask m) :
      (if M.card = 0 then 0 else L.weight M)*(U x-U (next M)) =
        L.weight M*(U x-U (next M)) := by
    by_cases hM : M.card = 0
    · have hempty : M = ∅ := Finset.card_eq_zero.mp hM
      subst M
      simp [next,selectedAfterMask,elitistSelect]
    · rw [if_neg hM]
  have hempty : L.weight ∅ = a := by
    simp [L,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,a]
  have hidentity : driftAt (Z.transition fit) U x =
      driftAt (L.transition fit) U x+a*driftAt (Q.transition fit) U x := by
    rw [← hdrop Z U,← hdrop L U,← hdrop Q U]
    change (∑ M, ((if M.card = 0 then 0 else L.weight M)+
      L.weight ∅*Q.weight M)*(U x-U (next M))) = _
    simp_rw [add_mul,mul_assoc,he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hempty]
  change driftAt (L.transition fit) U x-p^2*(1-p)^(m-2) ≤
    driftAt (Z.transition fit) U x-(p^2*(1-p)^(m-2)+a*u)
  rw [hidentity]
  have ha : 0 ≤ a := pow_nonneg (sub_nonneg.mpr hp1) _
  nlinarith only [mul_le_mul_of_nonneg_left hpair ha]

/-- Every actual cyclic entrance from a tree contains a feasible strictly
improving pair inside the causing mask,including accepted cost ties. The
retained-edge forest and exchange matching are constructed internally;no
progress,tree-extraction or continuation certificate is assumed. -/
theorem edgeSubset_cyclic_selected_contains_improving_pair
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).IsTree)
    (M : MutationMask m)
    (hcycle : ¬ (edgeSubsetGraph ends
      (selectedAfterMask (edgeSubsetFitness ends w penalty) x M)).IsAcyclic) :
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    ∃ i j : Fin m, i ≠ j ∧ ({i,j} : MutationMask m) ⊆ M ∧
      x i = true ∧ x j = false ∧ w j < w i ∧
      (edgeSubsetGraph ends (mutateWithMask x {i,j})).IsTree ∧
      C (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j}) < C x := by
  classical
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let y := selectedAfterMask fit x M
  have hycycle : ¬ (edgeSubsetGraph ends y).IsAcyclic := hcycle
  have hyinfo := edgeSubset_selected_connected_cost_le ends w (fun i => (hw i).le)
    penalty hpenalty x hx.connected M
  have hyconn : (edgeSubsetGraph ends y).Connected := hyinfo.1
  have hcostyx : C y ≤ C x := hyinfo.2
  have hraw : y = mutateWithMask x M := by
    by_cases ha : Accepts fit x (mutateWithMask x M)
    · exact elitistSelect_of_accepts fit x _ ha
    · have he : y = x := elitistSelect_of_rejects fit x _ ha
      have hc : (edgeSubsetGraph ends y).IsAcyclic := by rw [he]; exact hx.isAcyclic
      exact False.elim (hycycle hc)
  let F := (edgeSubsetGraph ends x) ⊓ (edgeSubsetGraph ends y)
  obtain ⟨R,hFR,hRy,hR⟩ := hyconn.exists_isTree_le_of_le_of_isAcyclic
    (show F ≤ edgeSubsetGraph ends y from inf_le_right)
    (hx.isAcyclic.anti (show F ≤ edgeSubsetGraph ends x from inf_le_left))
  let t : BitString m := fun i => decide (y i = true ∧ R.Adj (ends i).1 (ends i).2)
  have hti (i : Fin m) : t i = true ↔ y i = true ∧ R.Adj (ends i).1 (ends i).2 := by simp [t]
  have hsub (i : Fin m) (hi : t i = true) : y i = true := ((hti i).mp hi).1
  have hgraph : edgeSubsetGraph ends t = R := by
    ext u v
    constructor
    · intro ha
      change (∃ j, t j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v at ha
      obtain ⟨⟨j,hj,he⟩,_⟩ := ha
      have hm : s((ends j).1,(ends j).2) ∈ R.edgeSet := ((hti j).mp hj).2
      rw [he] at hm
      exact hm
    · intro ha
      have hg := hRy ha
      change (∃ j, y j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v at hg
      obtain ⟨⟨j,hj,he⟩,hne⟩ := hg
      change (∃ j, t j = true ∧ s((ends j).1,(ends j).2) = s(u,v)) ∧ u ≠ v
      refine ⟨⟨j,(hti j).mpr ⟨hj,?_⟩,he⟩,hne⟩
      change s((ends j).1,(ends j).2) ∈ R.edgeSet
      rw [he]
      exact ha
  have ht : (edgeSubsetGraph ends t).IsTree := by rw [hgraph]; exact hR
  have hretain (i : Fin m) (hxi : x i = true) (hyi : y i = true) : t i = true := by
    apply (hti i).mpr
    refine ⟨hyi,hFR ?_⟩
    exact ⟨⟨⟨i,hxi,rfl⟩,hnoloop i⟩,⟨⟨i,hyi,rfl⟩,hnoloop i⟩⟩
  have hextra : ∃ i : Fin m, y i = true ∧ t i = false := by
    by_contra hn
    have hty : t = y := by
      funext i
      cases ht0 : t i <;> cases hy0 : y i
      · rfl
      · exact False.elim (hn ⟨i,hy0,ht0⟩)
      · have h := hsub i ht0
        rw [hy0] at h
        contradiction
      · rfl
    apply hycycle
    rw [← hty]
    exact ht.isAcyclic
  obtain ⟨e,hye,hte⟩ := hextra
  have hterms (i : Fin m) : (if t i then w i else 0) ≤ (if y i then w i else 0) := by
    split_ifs with hti0 hyi0
    · exact le_rfl
    · exact False.elim (hyi0 (hsub i hti0))
    · exact (hw i).le
    · exact le_rfl
  have hterm : (if t e then w e else 0) < (if y e then w e else 0) := by
    simpa only [hte,hye,Bool.false_eq_true,if_false,if_true] using hw e
  have hcostty : C t < C y :=
    Finset.sum_lt_sum (fun i _ => hterms i) ⟨e,Finset.mem_univ e,hterm⟩
  obtain ⟨σ,hσ,_hmaskinj,hpairs⟩ :=
    edgeSubset_tree_exists_injective_pair_exchange ends hends hnoloop x t hx ht.connected
  let I := {i : Fin m // x i = true ∧ t i = false}
  have hmatched := matched_tree_cost_difference_le x t w (fun i => (hw i).le) σ hσ
    (fun i => (hpairs i).1) (fun i => (hpairs i).2.1)
  change C x-C t ≤ ∑ i : I, (w i.val-w (σ i)) at hmatched
  have hpositive : ∃ a : I, w (σ a) < w a.val := by
    by_contra hn
    have hnon : (∑ a : I, (w a.val-w (σ a))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro a _
      exact sub_nonpos.mpr (le_of_not_gt (fun h => hn ⟨a,h⟩))
    have hpos : 0 < C x-C t := sub_pos.mpr (hcostty.trans_le hcostyx)
    linarith only [hmatched,hnon,hpos]
  obtain ⟨a,ha⟩ := hpositive
  have hij : a.val ≠ σ a := by
    intro he
    have h := a.property.1
    rw [he,(hpairs a).2.1] at h
    contradiction
  have him : a.val ∈ M := by
    by_contra hn
    have hyi : y a.val = true := by
      rw [hraw]
      simpa only [mutateWithMask,if_neg hn] using a.property.1
    have h := hretain a.val a.property.1 hyi
    rw [a.property.2] at h
    contradiction
  have hjm : σ a ∈ M := by
    by_contra hn
    have hyj : y (σ a) = true := hsub _ (hpairs a).1
    rw [hraw] at hyj
    simp only [mutateWithMask,if_neg hn,(hpairs a).2.1,Bool.false_eq_true] at hyj
  have hmask : ({a.val,σ a} : MutationMask m) ⊆ M := by
    intro k hk
    rcases Finset.mem_insert.mp hk with he | he
    · simpa only [he] using him
    · simpa only [Finset.mem_singleton.mp he] using hjm
  have hgain := tree_pair_selected_gain_ge ends x hx a.val (σ a) a.property.1
    (hpairs a).2.1 (hpairs a).2.2 w penalty
  change w a.val-w (σ a) ≤ C x-C (selectedAfterMask fit x {a.val,σ a}) at hgain
  have hstrict : C (selectedAfterMask fit x {a.val,σ a}) < C x := by
    linarith only [hgain,ha]
  exact ⟨a.val,σ a,hij,hmask,a.property.1,(hpairs a).2.1,ha,(hpairs a).2.2,hstrict⟩

/-- Actual connected cost drift retains the weight of every deletable selected
edge. The old covering family and all singleton deletions share their exact
probability budget;overlaps are charged only once. No progress oracle is used. -/
theorem edgeSubset_connected_weight_drift_ge_deletable_surplus
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (x o : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (ho : (edgeSubsetGraph ends o).Connected)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (horder : law.weight {i,j} ≤ law.weight {i}) :
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let B := ∑ k ∈ (Finset.univ.filter (fun k : Fin m => x k = true ∧
      (edgeSubsetGraph ends (mutateWithMask x {k})).Connected)), w k
    law.weight {i,j}*(C x-C o)+(law.weight {i}-law.weight {i,j})*B ≤
      C x-expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x := by
  classical
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let fit := edgeSubsetFitness ends w penalty
  let gain := fun M : MutationMask m => C x-C (selectedAfterMask fit x M)
  let D := Finset.univ.filter (fun k : Fin m => x k = true ∧
    (edgeSubsetGraph ends (mutateWithMask x {k})).Connected)
  let A : Finset (MutationMask m) := D.image (fun k => {k})
  let qs := law.weight {i}
  let qp := law.weight {i,j}
  have hq : 0 ≤ qp := law.weight_nonneg _
  have hd : 0 ≤ qs-qp := sub_nonneg.mpr horder
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w (fun k => (hw k).le)
      penalty hpenalty x hx M).2
  obtain ⟨S,hS,hcover⟩ :=
    edgeSubset_connected_exists_covering_selected_gains ends hends hnoloop x o hx ho w hw penalty
  have hsingle (M : MutationMask m) (hc : M.card = 1) : law.weight M = qs :=
    law.card_invariant (by simpa only [Finset.card_singleton] using hc)
  have hpair (M : MutationMask m) (hc : M.card = 2) : law.weight M = qp :=
    law.card_invariant (by rw [Finset.card_pair hij]; exact hc)
  have hA (M : MutationMask m) (hM : M ∈ A) : M.card = 1 := by
    obtain ⟨k,_hk,rfl⟩ := Finset.mem_image.mp hM
    simp
  have hweight (M : MutationMask m) :
      (if M ∈ S then qp else 0)+(if M ∈ A then qs-qp else 0) ≤ law.weight M := by
    by_cases hMS : M ∈ S
    · by_cases hMA : M ∈ A
      · rw [if_pos hMS,if_pos hMA,hsingle M (hA M hMA)]
        linarith only []
      · rw [if_pos hMS,if_neg hMA,add_zero]
        rcases (hS M hMS).1 with hc | hc
        · rw [hsingle M hc]
          exact horder
        · rw [hpair M hc]
    · by_cases hMA : M ∈ A
      · rw [if_neg hMS,if_pos hMA,zero_add,hsingle M (hA M hMA)]
        linarith only [hq]
      · rw [if_neg hMS,if_neg hMA,zero_add]
        exact law.weight_nonneg M
  have hdelete (k : Fin m) (hk : k ∈ D) : w k ≤ gain {k} := by
    obtain ⟨hxk,hconn⟩ := (Finset.mem_filter.mp hk).2
    have hcost : C (mutateWithMask x {k}) = C x-w k := by
      calc
        C (mutateWithMask x {k}) = ∑ l,
            ((if x l then w l else 0)-(if l = k then w k else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : l = k
          · subst l; simp [mutateWithMask,hxk]
          · simp [mutateWithMask_single_other x k l hl,hl]
        _ = C x-w k := by rw [Finset.sum_sub_distrib]; simp [C]
    have h := connected_selected_gain_ge_raw ends x hx {k} hconn w penalty
    change C x-C (mutateWithMask x {k}) ≤ gain {k} at h
    rw [hcost] at h
    linarith only [h]
  have hB : (∑ k ∈ D, w k) ≤ ∑ M ∈ A, gain M := by
    dsimp only [A]
    rw [Finset.sum_image (by intro a _ b _ hab; exact Finset.singleton_injective hab)]
    exact Finset.sum_le_sum (fun k hk => hdelete k hk)
  have hexpand :
      (∑ M, ((if M ∈ S then qp else 0)+(if M ∈ A then qs-qp else 0))*gain M) =
        qp*(∑ M ∈ S, gain M)+(qs-qp)*(∑ M ∈ A, gain M) := by
    simp_rw [add_mul,ite_mul,zero_mul]
    rw [Finset.sum_add_distrib]
    simp [← Finset.mul_sum]
  have hsum : qp*(C x-C o)+(qs-qp)*(∑ k ∈ D, w k) ≤ ∑ M, law.weight M*gain M := by
    calc
      _ ≤ qp*(∑ M ∈ S, gain M)+(qs-qp)*(∑ M ∈ A, gain M) :=
        add_le_add (mul_le_mul_of_nonneg_left hcover hq) (mul_le_mul_of_nonneg_left hB hd)
      _ = ∑ M, ((if M ∈ S then qp else 0)+(if M ∈ A then qs-qp else 0))*gain M := hexpand.symm
      _ ≤ ∑ M, law.weight M*gain M :=
        Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_right (hweight M) (hgain M))
  have heq : (∑ M, law.weight M*gain M) = C x-expectedValueAfter (law.transition fit) C x := by
    have hp := pushforwardWeight_expectation law.weight (selectedAfterMask fit x) C
    change (∑ M, law.weight M*(C x-C (selectedAfterMask fit x M))) =
      C x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*C y
    rw [hp]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- A cyclic connected selected graph has at least three coordinates whose
singleton deletion stays connected.The existing cycle-edge argument is shared
by the cost drift and the independent two-level cleanup drift. -/
private theorem edgeSubset_cyclic_deletable_card
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    3 ≤ (Finset.univ.filter (fun k : Fin m => x k = true ∧
      (edgeSubsetGraph ends (mutateWithMask x {k})).Connected)).card := by
  classical
  let G := edgeSubsetGraph ends x
  let D := Finset.univ.filter (fun k : Fin m => x k = true ∧
    (edgeSubsetGraph ends (mutateWithMask x {k})).Connected)
  have hex : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
    by_contra hn
    apply hcycle
    intro v p hp
    exact hn ⟨v,p,hp⟩
  obtain ⟨v,p,hp⟩ := hex
  let E := p.edges.toFinset
  have hEcard : 3 ≤ E.card := by
    dsimp only [E]
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,SimpleGraph.Walk.length_edges]
    exact hp.three_le_length
  have hrep (e : E) : ∃ k : Fin m, x k = true ∧ s((ends k).1,(ends k).2) = e.val := by
    have he : e.val ∈ G.edgeSet := p.edges_subset_edgeSet (List.mem_toFinset.mp e.property)
    change e.val ∈ (edgeSubsetGraph ends x).edgeSet at he
    rw [edgeSubsetGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1
  choose f hfx hfe using hrep
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (hfe a).symm.trans ((congrArg (fun k => s((ends k).1,(ends k).2)) hab).trans (hfe b))
  have hchild (k : Fin m) (hnb : ¬ G.IsBridge s((ends k).1,(ends k).2)) :
      (edgeSubsetGraph ends (mutateWithMask x {k})).Connected := by
    have hle : G.deleteEdges {s((ends k).1,(ends k).2)} ≤
        edgeSubsetGraph ends (mutateWithMask x {k}) := by
      intro a b hab
      obtain ⟨hadj,hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
      change (∃ j, x j = true ∧ s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b at hadj
      obtain ⟨⟨j,hj,hej⟩,habne⟩ := hadj
      have hjk : j ≠ k := by
        intro h
        subst j
        exact hne (by simpa only [Set.mem_singleton_iff] using hej.symm)
      change (∃ j, mutateWithMask x {k} j = true ∧
        s((ends j).1,(ends j).2) = s(a,b)) ∧ a ≠ b
      exact ⟨⟨j,by simpa only [mutateWithMask_single_other x k j hjk] using hj,hej⟩,habne⟩
    exact (hconn.connected_delete_edge_of_not_isBridge hnb).mono hle
  have hfD (e : E) : f e ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hfx e,hchild (f e) ?_⟩
    intro hb
    apply hb.notMem_edges_of_isCycle hp
    rw [hfe e]
    exact List.mem_toFinset.mp e.property
  let fD : E → D := fun e => ⟨f e,hfD e⟩
  have hfDinj : Function.Injective fD := by
    intro a b hab
    apply hfinj
    exact congrArg Subtype.val hab
  have hcard : 3 ≤ D.card := by
    apply hEcard.trans
    simpa using Fintype.card_le_of_injective fD hfDinj
  exact hcard

/-- A connected cyclic genotype has at least three distinct actual deletable
cycle coordinates. Positive integer gains and exact singleton symmetry yield
three singleton masses of cost drift for the original all-radius selection. -/
theorem edgeSubset_cyclic_integer_weight_drift_ge_three_singletons
    {V : Type*} [Finite V] {m : ℕ} (ends : Fin m → V × V)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i : Fin m)
    (x : BitString m) (hconn : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    let w := fun k => (W k : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    3*law.weight {i} ≤ C x-
      expectedValueAfter (law.transition (edgeSubsetFitness ends w penalty)) C x := by
  classical
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let fit := edgeSubsetFitness ends w penalty
  let gain := fun M : MutationMask m => C x-C (selectedAfterMask fit x M)
  let D := Finset.univ.filter (fun k : Fin m => x k = true ∧
    (edgeSubsetGraph ends (mutateWithMask x {k})).Connected)
  have hcard : 3 ≤ D.card := edgeSubset_cyclic_deletable_card ends x hconn hcycle
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w (fun k => (hwR k).le)
      penalty hpenalty x hconn M).2
  have hunit (k : Fin m) (hk : k ∈ D) : (1 : ℝ) ≤ gain {k} := by
    obtain ⟨hxk,hkconn⟩ := (Finset.mem_filter.mp hk).2
    have hcost : C (mutateWithMask x {k}) = C x-w k := by
      calc
        C (mutateWithMask x {k}) = ∑ l,
            ((if x l then w l else 0)-(if l = k then w k else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : l = k
          · subst l; simp [mutateWithMask,hxk]
          · simp [mutateWithMask_single_other x k l hl,hl]
        _ = C x-w k := by rw [Finset.sum_sub_distrib]; simp [C]
    have h := connected_selected_gain_ge_raw ends x hconn {k} hkconn w penalty
    change C x-C (mutateWithMask x {k}) ≤ gain {k} at h
    rw [hcost] at h
    have hW : (1 : ℤ) ≤ W k := by have := hw k; omega
    have hw1 : (1 : ℝ) ≤ w k := by change (1 : ℝ) ≤ (W k : ℝ); exact_mod_cast hW
    linarith only [h,hw1]
  let S : Finset (MutationMask m) := D.image (fun k => {k})
  have hsum : 3*law.weight {i} ≤ ∑ M, law.weight M*gain M := by
    have hcardR : (3 : ℝ) ≤ D.card := by exact_mod_cast hcard
    calc
      3*law.weight {i} ≤ (D.card : ℝ)*law.weight {i} :=
        mul_le_mul_of_nonneg_right hcardR (law.weight_nonneg _)
      _ = ∑ k ∈ D, law.weight {i}*1 := by simp
      _ ≤ ∑ k ∈ D, law.weight {k}*gain {k} := by
        apply Finset.sum_le_sum
        intro k hk
        have he : law.weight {k} = law.weight {i} := law.card_invariant (by simp)
        rw [he]
        exact mul_le_mul_of_nonneg_left (hunit k hk) (law.weight_nonneg _)
      _ = ∑ M ∈ S, law.weight M*gain M := by
        dsimp only [S]
        rw [Finset.sum_image (by intro a _ b _ hab; exact Finset.singleton_injective hab)]
      _ ≤ ∑ M, law.weight M*gain M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun M _ _ => mul_nonneg (law.weight_nonneg M) (hgain M))
  have heq : (∑ M, law.weight M*gain M) = C x-expectedValueAfter (law.transition fit) C x := by
    have ht := pushforwardWeight_expectation law.weight (selectedAfterMask fit x) C
    change (∑ M, law.weight M*(C x-C (selectedAfterMask fit x M))) =
      C x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*C y
    rw [ht]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  rw [heq] at hsum
  exact hsum

/-- Actual literal integer threshold runtime with the three-singleton cyclic
rate. Intrinsic optimum,maximum and original query clocks are constructed or
reused;physical evaluations retain initialization+1. No progress oracle. -/
theorem edgeSubset_integer_three_singleton_threshold_query_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            ENNReal.ofReal R+1 := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let s := (k : ℝ)+1
  let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hη : 0 < η := lt_min (lt_min hsingle hpair) (div_pos (mul_pos (by norm_num) hsingle) hs)
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,hFnonneg,hFzero,_oldDrift⟩ :=
    edgeSubset_exists_integer_threshold_potential_drift ends hends hnoloop W hw
      penalty hpenalty law i j hij hambient k
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let F := fun z : BitString m =>
    if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then f (C z-C o) else 0
  change ∀ z, 0 ≤ F z at hFnonneg
  change ∀ z, (edgeSubsetGraph ends z).Connected → (F z = 0 ↔ z ∈ T) at hFzero
  let δ := min (law.weight {i}) (law.weight {i,j})
  let G := fun z : BitString m => C z-C o
  obtain ⟨hfnonneg,_hfmono,hscale⟩ := edgeSubset_thresholdPotential_scalar s hs
  have hG (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : 0 ≤ G z :=
    sub_nonneg.mpr (hopt z hz)
  have hFactive (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) (hb : z ∉ T) :
      F z = f (G z) := if_pos ⟨hz,hb⟩
  have hclip (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : F z ≤ f (G z) := by
    by_cases ha : (edgeSubsetGraph ends z).Connected ∧ z ∉ T
    · exact (if_pos ha).le
    · rw [show F z = 0 from if_neg ha]
      exact hfnonneg _ (hG z hz)

  have hexp (x : BitString m) (H : BitString m → ℝ) :
      H x-expectedValueAfter P H x =
        ∑ M, law.weight M*(H x-H (selectedAfterMask fit x M)) := by
    change H x-(∑ z, pushforwardWeight law.weight (selectedAfterMask fit x) z*H z) = _
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hdrift : ∀ x, (edgeSubsetGraph ends x).Connected → x ∉ T →
      η ≤ F x-expectedValueAfter P F x := by
    intro x hx hb
    let next := selectedAfterMask fit x
    have hnext (M : MutationMask m) :
        (edgeSubsetGraph ends (next M)).Connected ∧ C (next M) ≤ C x :=
      edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le) penalty hpenalty x hx M
    have hGnext (M : MutationMask m) : 0 ≤ G (next M) ∧ G (next M) ≤ G x :=
      ⟨hG _ (hnext M).1,sub_le_sub_right (hnext M).2 _⟩
    rw [hexp x F]
    by_cases hhigh : s ≤ G x
    · have hgpos : 0 < G x := hs.trans_le hhigh
      have hpoint (M : MutationMask m) :
          C x-C (next M) ≤ G x*(F x-F (next M)) := by
        have h := hscale (G x) (G (next M)) hhigh (hGnext M).1 (hGnext M).2
        have hc := hclip (next M) (hnext M).1
        rw [hFactive x hx hb]
        dsimp only [G] at h ⊢
        nlinarith only [h,hc,hgpos]
      have hcost := edgeSubset_connected_weight_drift_ge
        ends hends hnoloop x o hx ho.connected w hwR penalty hpenalty law i j hij
      change δ*G x ≤ C x-expectedValueAfter P C x at hcost
      rw [hexp x C] at hcost
      have hsum : δ*G x ≤ G x*∑ M, law.weight M*(F x-F (next M)) := by
        calc
          δ*G x ≤ ∑ M, law.weight M*(C x-C (next M)) := hcost
          _ ≤ ∑ M, law.weight M*(G x*(F x-F (next M))) :=
            Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
          _ = G x*∑ M, law.weight M*(F x-F (next M)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro M _
            ring
      have hd : δ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
        (mul_le_mul_iff_right₀ hgpos).mp (by simpa only [mul_comm δ (G x)] using hsum)
      exact (min_le_left _ _).trans hd
    · have hlow : G x < s := lt_of_not_ge hhigh
      have hgap : G x ≤ (k : ℝ) := by
        by_contra hn
        have h := integer_edgeCost_gap_ge_succ W x o k (lt_of_not_ge hn)
        exact (not_le_of_gt hlow) h
      have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
        intro ha
        apply hb
        exact ⟨⟨hx,ha⟩,by dsimp only [G] at hgap; linarith only [hgap]⟩
      have hpoint (M : MutationMask m) :
          (C x-C (next M))/s ≤ F x-F (next M) := by
        have hc := hclip (next M) (hnext M).1
        have hl : G (next M) ≤ s := (hGnext M).2.trans hlow.le
        rw [show f (G (next M)) = G (next M)/s from if_pos hl] at hc
        rw [hFactive x hx hb,show f (G x) = G x/s from if_pos hlow.le]
        dsimp only [G] at hc ⊢
        simp only [sub_div] at hc ⊢
        linarith only [hc]
      have hcost := edgeSubset_cyclic_integer_weight_drift_ge_three_singletons
        ends W hw penalty hpenalty law i x hx hcycle
      change 3*law.weight {i} ≤ C x-expectedValueAfter P C x at hcost
      rw [hexp x C] at hcost
      have hsum : (3*law.weight {i})/s ≤ ∑ M, law.weight M*(F x-F (next M)) := by
        calc
          (3*law.weight {i})/s ≤ (∑ M, law.weight M*(C x-C (next M)))/s :=
            div_le_div_of_nonneg_right hcost hs.le
          _ = ∑ M, law.weight M*((C x-C (next M))/s) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro M _
            ring
          _ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
            Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
      exact (min_le_right _ _).trans hsum
  let A : Set (BitString m) := {z | F z = 0}
  have hP : IsStochastic P := law.transition_stochastic fit
  have hA (z : BitString m) (hz : z ∉ A) : η ≤ driftAt P F z := by
    have hc : (edgeSubsetGraph ends z).Connected := by
      by_contra hn
      exact hz (show F z = 0 from if_neg (by intro h; exact hn h.1))
    exact hdrift z hc (fun ht => hz ((hFzero z hc).mpr ht))
  have hselected (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
      runtimeSup P T x ≤ ENNReal.ofReal (η⁻¹*F x) := by
    have hb := additiveDrift_runtimeSup_le P A F η hP hη hFnonneg (fun _ h => h) hA x
    have he : runtimeSup P A x = runtimeSup P T x := by
      unfold runtimeSup
      congr 1
      funext N
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected
        ends w hwR penalty hpenalty law A T (fun z hz => hFzero z hz) N x hx)
    rw [he] at hb
    exact hb
  have hm : 0 < m := by have hi := i.isLt; omega
  obtain ⟨wmax,hatt,hmax,henvelope⟩ := edgeSubset_exists_initial_weight_envelope
    ends hends hnoloop w (fun i => (hwR i).le) hm
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let R := if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1
  have hbudget : η⁻¹*F x ≤ R := by
    by_cases ht : C x ≤ C o+k
    · have hf : F x = 0 := (hFzero x hx.connected).mpr ⟨hx,ht⟩
      simp only [R,if_pos ht,hf,mul_zero,le_refl]
    · have hg : (k : ℝ) < C x-C o := by linarith only [lt_of_not_ge ht]
      have hsg : s ≤ C x-C o := integer_edgeCost_gap_ge_succ W x o k hg
      have hgpos : 0 < C x-C o := hs.trans_le hsg
      have hf : F x = f (C x-C o) := if_pos ⟨hx.connected,fun h => ht h.2⟩
      have hform : f (C x-C o) = 1+Real.log ((C x-C o)/s) := by
        by_cases hle : C x-C o ≤ s
        · have he : C x-C o = s := le_antisymm hle hsg
          simp [f,he,hs.ne']
        · exact if_neg hle
      have hB : C x-C o ≤ B := henvelope x hx o
      have hl := Real.log_le_log (div_pos hgpos hs) (div_le_div_of_nonneg_right hB hs.le)
      rw [hf,hform]
      change η⁻¹*(1+Real.log ((C x-C o)/s)) ≤ if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (inv_nonneg.mpr hη.le)
  have hsel := (hselected x hx.connected).trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨hraw,hphysical⟩ := edgeSubset_query_runtime_le_selected ends w penalty law T x
  refine ⟨hsel,hraw.trans hsel,?_⟩
  exact hphysical.trans (add_le_add hsel (le_refl (1 : ENNReal)))

private theorem six_singleton_pair_mass_bound {m : ℕ}
    (law : StaticUnaryUnbiasedMutation m) (hm : 6 ≤ m)
    (i j : Fin m) (hij : i ≠ j) :
    6*law.weight {i}+law.weight {i,j} ≤ 1 := by
  classical
  let A : Finset (MutationMask m) := Finset.univ.image (fun k : Fin m => {k})
  have hnot : ({i,j} : MutationMask m) ∉ A := by
    intro h
    obtain ⟨k,_hk,he⟩ := Finset.mem_image.mp h
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton,Finset.card_pair hij] at hc
    omega
  have hsingle (k : Fin m) : law.weight {k} = law.weight {i} :=
    law.card_invariant (by simp)
  have hsumA : (∑ M ∈ A, law.weight M) = (m : ℝ)*law.weight {i} := by
    dsimp only [A]
    rw [Finset.sum_image (by intro a _ b _ hab; exact Finset.singleton_injective hab)]
    simp_rw [hsingle]
    simp
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert ({i,j} : MutationMask m) A))
    (fun M _ _ => law.weight_nonneg M)
  rw [law.weight_sum,Finset.sum_insert hnot,hsumA] at hsum
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hscale := mul_le_mul_of_nonneg_right hmR (law.weight_nonneg ({i} : MutationMask m))
  linarith only [hsum,hscale]

private theorem three_singleton_rate_startup_margin_of_mass {m : ℕ}
    (law : StaticUnaryUnbiasedMutation m)
    (i j : Fin m) (hbudget : 6*law.weight {i}+law.weight {i,j} ≤ 1) (s : ℝ) (hs : 0 < s) :
    let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
    η*(2*s+1) ≤ 1 ∧ η ≤ Real.log ((s+1/2)/s) := by
  let a : MutationMask m := {i}
  let c : MutationMask m := {i,j}
  let η := min (min (law.weight a) (law.weight c)) ((3*law.weight a)/s)
  have hmass : 6*law.weight a+law.weight c ≤ 1 :=
    hbudget
  have hes : η*s ≤ 3*law.weight a := (le_div_iff₀ hs).mp (min_le_right _ _)
  have hep : η ≤ law.weight c := (min_le_left _ _).trans (min_le_right _ _)
  have hcap : η*(2*s+1) ≤ 1 := by nlinarith only [hes,hep,hmass]
  have hd : 0 < 2*s+1 := by linarith only [hs]
  have hel : η ≤ 1/(2*s+1) := (le_div_iff₀ hd).mpr hcap
  have hhalf : 0 < s+(1/2 : ℝ) := by linarith only [hs]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hhalf hs)
  have hid : 1-((s+(1/2 : ℝ))/s)⁻¹ = 1/(2*s+1) := by
    rw [inv_div]
    field_simp [hs.ne',hhalf.ne',hd.ne']
    ring
  rw [hid] at hlog
  exact ⟨hcap,hel.trans hlog⟩

private theorem three_singleton_rate_startup_margin {m : ℕ}
    (law : StaticUnaryUnbiasedMutation m) (hm : 6 ≤ m)
    (i j : Fin m) (hij : i ≠ j) (s : ℝ) (hs : 0 < s) :
    let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
    η*(2*s+1) ≤ 1 ∧ η ≤ Real.log ((s+1/2)/s) := by
  exact three_singleton_rate_startup_margin_of_mass law i j
    (six_singleton_pair_mass_bound law hm i j hij) s hs

/-- Shared actual harmonic proof;public endpoints derive the analytic margin internally. -/
private theorem edgeSubset_three_singleton_physical_of_startup_margin
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ)
    (hstartup : min (min (law.weight {i}) (law.weight {i,j}))
      ((3*law.weight {i})/((k : ℝ)+1)) ≤
        Real.log ((((k : ℝ)+1)+1/2)/((k : ℝ)+1))) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let I := fun z : BitString m => ∑ i, if z i then W i else 0
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let J := edgeSubset_queryTransition ends w penalty law
  let S := k+1
  let s := (k : ℝ)+1
  let δ := min (law.weight {i}) (law.weight {i,j})
  let η := min δ ((3*law.weight {i})/s)
  let φ := fun n : ℕ => if n ≤ S then (n : ℝ)/(S : ℝ) else 1+harmonicReal n-harmonicReal S
  have hsN : 0 < S := by dsimp only [S]; omega
  have hs : 0 < s := by dsimp only [s]; positivity
  have hScast : (S : ℝ) = s := by simp only [S,Nat.cast_add,Nat.cast_one,s]
  have hη : 0 < η := lt_min (lt_min hsingle hpair) (div_pos (mul_pos (by norm_num) hsingle) hs)
  have hwR : ∀ i, 0 < w i := by
    intro i
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ := edgeSubset_integer_three_singleton_threshold_query_runtime_bound
    ends hends hnoloop W hw penalty hpenalty law i j hij hsingle hpair hambient k
  let N := fun z : BitString m => (I z-I o).toNat
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let A : Set (BitString m) := {z | z ∈ T ∨ ¬ (edgeSubsetGraph ends z).Connected}
  let F := fun z : BitString m => if (edgeSubsetGraph ends z).Connected ∧ z ∉ T then φ (N z) else 0
  have hIcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : z i = true <;> simp [hz]
  have hNcast (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      (N z : ℝ) = C z-C o := by
    have hI : 0 ≤ I z-I o := by
      have hR : (0 : ℝ) ≤ ((I z-I o : ℤ) : ℝ) := by
        rw [Int.cast_sub,hIcast z,hIcast o]
        exact sub_nonneg.mpr (hopt z hz)
      exact_mod_cast hR
    have he := Int.toNat_of_nonneg hI
    have hr := congrArg (fun t : ℤ => (t : ℝ)) he
    simpa only [Int.cast_natCast,Int.cast_sub,hIcast] using hr
  obtain ⟨hfnonneg,hscale,hlow,hshift⟩ := discrete_threshold_harmonic_certificate S hsN
  change ∀ n, 0 ≤ φ n at hfnonneg
  have hFactive (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) (ht : z ∉ T) :
      F z = φ (N z) := if_pos ⟨hz,ht⟩
  have hclip (z : BitString m) : F z ≤ φ (N z) := by
    dsimp only [F]
    split_ifs
    · exact le_rfl
    · exact hfnonneg _
  have hFnonneg (z : BitString m) : 0 ≤ F z := by
    dsimp only [F]
    split_ifs
    · exact hfnonneg _
    · exact le_rfl
  have hzero (z : BitString m) (hz : z ∈ A) : F z = 0 := by
    change z ∈ T ∨ ¬ (edgeSubsetGraph ends z).Connected at hz
    exact if_neg (by intro h; rcases hz with ht | hc; exact h.2 ht; exact hc h.1)
  have hexp (x : BitString m) (H : BitString m → ℝ) : H x-expectedValueAfter P H x =
      ∑ M, law.weight M*(H x-H (selectedAfterMask fit x M)) := by
    change H x-(∑ z, pushforwardWeight law.weight (selectedAfterMask fit x) z*H z) = _
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hdrift (x : BitString m) (ha : x ∉ A) : η ≤ driftAt P F x := by
    have hx : (edgeSubsetGraph ends x).Connected := by
      by_contra hn
      exact ha (Or.inr hn)
    have hb : x ∉ T := fun ht => ha (Or.inl ht)
    let next := selectedAfterMask fit x
    have hnext (M : MutationMask m) :
        (edgeSubsetGraph ends (next M)).Connected ∧ C (next M) ≤ C x :=
      edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le) penalty hpenalty x hx M
    have hNle (M : MutationMask m) : N (next M) ≤ N x := by
      have hR : (N (next M) : ℝ) ≤ N x := by
        rw [hNcast _ (hnext M).1,hNcast x hx]
        exact sub_le_sub_right (hnext M).2 _
      exact_mod_cast hR
    change η ≤ F x-expectedValueAfter P F x
    rw [hexp x F]
    by_cases hhigh : S ≤ N x
    · have hnpos : (0 : ℝ) < N x := by exact_mod_cast (lt_of_lt_of_le hsN hhigh)
      have hpoint (M : MutationMask m) :
          C x-C (next M) ≤ (N x : ℝ)*(F x-F (next M)) := by
        have h := hscale (N x) (N (next M)) hhigh (hNle M)
        change (N x : ℝ)-(N (next M) : ℝ) ≤ (N x : ℝ)*(φ (N x)-φ (N (next M))) at h
        have hc := hclip (next M)
        rw [hFactive x hx hb]
        have he : (N x : ℝ)-(N (next M) : ℝ) = C x-C (next M) := by
          rw [hNcast x hx,hNcast _ (hnext M).1]
          ring
        rw [he] at h
        nlinarith only [h,hc,hnpos]
      have hcost := edgeSubset_connected_weight_drift_ge ends hends hnoloop x o hx ho.connected
        w hwR penalty hpenalty law i j hij
      change δ*(C x-C o) ≤ C x-expectedValueAfter P C x at hcost
      rw [← hNcast x hx,hexp x C] at hcost
      have hsum : δ*(N x : ℝ) ≤ (N x : ℝ)*∑ M, law.weight M*(F x-F (next M)) := by
        calc
          δ*(N x : ℝ) ≤ ∑ M, law.weight M*(C x-C (next M)) := hcost
          _ ≤ ∑ M, law.weight M*((N x : ℝ)*(F x-F (next M))) :=
            Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
          _ = (N x : ℝ)*∑ M, law.weight M*(F x-F (next M)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro M _
            ring
      have hd : δ ≤ ∑ M, law.weight M*(F x-F (next M)) :=
        (mul_le_mul_iff_right₀ hnpos).mp (by simpa only [mul_comm δ (N x : ℝ)] using hsum)
      exact (min_le_left _ _).trans hd
    · have hnlow : N x ≤ k := by dsimp only [S] at hhigh; omega
      have hgap : C x-C o ≤ (k : ℝ) := by
        rw [← hNcast x hx]
        exact_mod_cast hnlow
      have hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic := by
        intro hc
        exact hb ⟨⟨hx,hc⟩,by linarith only [hgap]⟩
      have hpoint (M : MutationMask m) : (C x-C (next M))/s ≤ F x-F (next M) := by
        have h := hlow (N x) (N (next M)) (le_of_not_ge hhigh) (hNle M)
        change φ (N x)-φ (N (next M)) = ((N x : ℝ)-(N (next M) : ℝ))/(S : ℝ) at h
        rw [hScast,hNcast x hx,hNcast _ (hnext M).1] at h
        have hc := hclip (next M)
        rw [hFactive x hx hb]
        have he : ((C x-C o)-(C (next M)-C o))/s = (C x-C (next M))/s := by ring
        rw [he] at h
        linarith only [h,hc]
      have hcost := edgeSubset_cyclic_integer_weight_drift_ge_three_singletons ends W hw penalty hpenalty law i x hx hcycle
      change 3*law.weight {i} ≤ C x-expectedValueAfter P C x at hcost
      rw [hexp x C] at hcost
      have hsum : (3*law.weight {i})/s ≤ ∑ M, law.weight M*(F x-F (next M)) := by
        calc
          (3*law.weight {i})/s ≤ (∑ M, law.weight M*(C x-C (next M)))/s := div_le_div_of_nonneg_right hcost hs.le
          _ = ∑ M, law.weight M*((C x-C (next M))/s) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro M _
            ring
          _ ≤ _ := Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hpoint M) (law.weight_nonneg M))
      exact (min_le_right _ _).trans hsum
  have hselected (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected) :
      runtimeSup P T x ≤ ENNReal.ofReal (η⁻¹*F x) := by
    have hb := additiveDrift_runtimeSup_le P A F η (law.transition_stochastic fit) hη hFnonneg hzero hdrift x
    have he : runtimeSup P A x = runtimeSup P T x := by
      unfold runtimeSup
      congr 1
      funext n
      exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected ends w hwR penalty hpenalty law
        A T (by intro z hz; simp [A,hz]) n x hx)
    rw [he] at hb
    exact hb
  have hmargin := hstartup
  change η ≤ Real.log ((s+1/2)/s) at hmargin
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  let B := ((Nat.card V-1 : ℕ) : ℝ)*wmax
  let R := if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
  obtain ⟨hsel,hraw,hphysical⟩ := hbounds x hx
  change runtimeSup P T x ≤ ENNReal.ofReal R at hsel
  change runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R at hraw
  change (∫⁻ path : ℕ → (BitString m × BitString m),
    transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
    ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      ENNReal.ofReal R+1 at hphysical
  change runtimeSup P T x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ T} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ T} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      if C x ≤ C o+k then 1 else ENNReal.ofReal R
  refine ⟨hsel,hraw,?_⟩
  by_cases ht : C x ≤ C o+k
  · have hR : R = 0 := if_pos ht
    rw [hR,ENNReal.ofReal_zero,zero_add] at hphysical
    simpa only [if_pos ht] using hphysical
  · have hsg : S ≤ N x := by
      have h := integer_edgeCost_gap_ge_succ W x o k (by linarith only [lt_of_not_ge ht])
      rw [← hNcast x hx.connected] at h
      change s ≤ (N x : ℝ) at h
      rw [← hScast] at h
      exact_mod_cast h
    have hcost : C x ≤ B := edgeSubset_tree_cost_le_wmax ends hends hnoloop w wmax hmax x hx
    have hoptone : (1 : ℝ) ≤ C o := edgeSubset_integer_tree_cost_one_le ends hends hnoloop W hw i o ho
    have hB : (N x : ℝ)+1 ≤ B := by rw [hNcast x hx.connected]; linarith only [hcost,hoptone]
    have hshiftN := hshift (N x) hsg
    change φ (N x)+Real.log (((S : ℝ)+1/2)/(S : ℝ)) ≤ 1+Real.log (((N x : ℝ)+1/2)/(S : ℝ)) at hshiftN
    rw [hScast] at hshiftN
    have hlog := Real.log_le_log (div_pos (by positivity : (0 : ℝ) < (N x : ℝ)+1/2) hs)
      (div_le_div_of_nonneg_right (by linarith only [hB] : (N x : ℝ)+1/2 ≤ B) hs.le)
    have hbudget : F x+η ≤ 1+Real.log (B/s) := by
      rw [hFactive x hx.connected (fun h => ht h.2)]
      linarith only [hshiftN,hmargin,hlog]
    have hform : η⁻¹*F x+1 ≤ R := by
      change η⁻¹*F x+1 ≤ if C x ≤ C o+k then 0 else η⁻¹*(1+Real.log (B/s))
      rw [if_neg ht]
      calc
        η⁻¹*F x+1 = η⁻¹*(F x+η) := by rw [mul_add,inv_mul_cancel₀ hη.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hη.le)
    have hsum : ENNReal.ofReal (η⁻¹*F x)+1 = ENNReal.ofReal (η⁻¹*F x+1) := by
      rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hη.le) (hFnonneg x)) (by norm_num)]
      norm_num
    have hc := (edgeSubset_query_runtime_le_selected ends w penalty law T x).2
    have hb := hc.trans (add_le_add (hselected x hx.connected) (le_refl (1 : ENNReal)))
    rw [hsum] at hb
    simpa only [if_neg ht] using hb.trans (ENNReal.ofReal_le_ofReal hform)


/-- Actual stronger integer threshold physical runtime for m>=6. The
normalized singleton/pair budget and discrete harmonic margin absorb initial
one internally;initial targets retain physical1 and active starts use R. -/
theorem edgeSubset_integer_three_singleton_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (hm : 6 ≤ m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected) (k : ℕ) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let s := (k : ℝ)+1
    let η := min (min (law.weight {i}) (law.weight {i,j})) ((3*law.weight {i})/s)
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            η⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/s))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  exact edgeSubset_three_singleton_physical_of_startup_margin ends hends hnoloop W hw
    penalty hpenalty law i j hij hsingle hpair hambient k
    (three_singleton_rate_startup_margin law hm i j hij ((k : ℝ)+1) (by positivity)).2
/-- Expanded actual named-law source coefficient and physical count on m>=6;
uses the verified three-singleton harmonic startup bound. -/
theorem edgeSubset_independent_three_singleton_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 6 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : k+1 ≤ 3*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            ((m : ℝ)^2/(1-p)^(m-2))*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  have hsingle : law.weight {i} = p*(1-p)^(m-1) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {i,j} = p^2*(1-p)^(m-2) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
  have hsp : 0 < law.weight {i} := by rw [hsingle]; exact mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)
  have hpp : 0 < law.weight {i,j} := by rw [hpair]; exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hmin : min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} := by
    rw [hsingle,hpair]
    exact independent_singleton_pair_min (by omega) p hp0.le hhalf
  have hmass : law.weight {i} = law.weight {i,j}*((m : ℝ)-1) := by
    have he : p*((m : ℝ)-1) = 1-p := by
      dsimp only [p]
      field_simp
    rw [hsingle,hpair,show m-1 = (m-2)+1 by omega,pow_succ]
    rw [← he]
    ring
  have hks : s ≤ 3*((m : ℝ)-1) := by
    have hr : ((k+1 : ℕ) : ℝ) ≤ ((3*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ m by omega),
      Nat.cast_ofNat,Nat.cast_one,s] using hr
  have hbalance : law.weight {i,j}*s ≤ 3*law.weight {i} := by
    rw [hmass]
    calc
      _ ≤ law.weight {i,j}*(3*((m : ℝ)-1)) :=
        mul_le_mul_of_nonneg_left hks (law.weight_nonneg _)
      _ = _ := by ring
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      ((3*law.weight {i})/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hcoeff : (law.weight {i,j})⁻¹ = (m : ℝ)^2/(1-p)^(m-2) := by
    rw [hpair]
    dsimp only [p]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_three_singleton_threshold_physical_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law hm i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  simpa only [heta,hcoeff] using hbounds x hx


/-- Expanded actual named-law source coefficient and physical count on m>=6;
uses the verified three-singleton harmonic startup bound. -/
theorem edgeSubset_zeroToTwo_three_singleton_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 6 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : (k+1)*(3*m-2) ≤ 3*m*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0.le hp1.le
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  obtain ⟨hsingle,hpair,hmin⟩ := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min (by omega) i j hij
  change law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) at hsingle
  change law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) at hpair
  change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
  have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
    (m := m) (by omega) p hp0.le hp1.le).2 hp0 hp1
  have hsp : 0 < law.weight {i} := hpositive {i} (by simp)
  have hpp : 0 < law.weight {i,j} := hpositive {i,j} (by simp)
  have hpoly : ((k : ℝ)+1)*(3*(m : ℝ)-2) ≤ 3*(m : ℝ)*((m : ℝ)-1) := by
    have h3 : 2 ≤ 3*m := by omega
    have h1 : 1 ≤ m := by omega
    have hr : (((k+1)*(3*m-2) : ℕ) : ℝ) ≤ ((3*m*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h3,Nat.cast_sub h1,Nat.cast_ofNat,Nat.cast_one] using hr
  have hfrac : ((3*(m : ℝ)-2)/(m : ℝ)^3)*s ≤ 3*(((m : ℝ)-1)/(m : ℝ)^2) := by
    have hr := div_le_div_of_nonneg_right hpoly (pow_nonneg hm0.le 3)
    have he : (3*(m : ℝ)*((m : ℝ)-1))/(m : ℝ)^3 = 3*(((m : ℝ)-1)/(m : ℝ)^2) := by
      field_simp [hm0.ne']
    rw [he] at hr
    change ((3*(m : ℝ)-2)/(m : ℝ)^3)*((k : ℝ)+1) ≤ 3*(((m : ℝ)-1)/(m : ℝ)^2)
    calc
      _ = (((k : ℝ)+1)*(3*(m : ℝ)-2))/(m : ℝ)^3 := by ring
      _ ≤ _ := hr
  have hbalance : law.weight {i,j}*s ≤ 3*law.weight {i} := by
    rw [hsingle,hpair]
    calc
      ((1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3))*s =
          (1-p)^(m-2)*(((3*(m : ℝ)-2)/(m : ℝ)^3)*s) := by ring
      _ ≤ (1-p)^(m-2)*(3*(((m : ℝ)-1)/(m : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1.le) _)
      _ = _ := by ring
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      ((3*law.weight {i})/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hq : law.weight {i,j} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
      (m := m) (by omega) p hp0.le hp1.le).1 {i,j}
    change law.weight {i,j} = _ at h
    simpa only [Finset.card_pair hij,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_integer_three_singleton_threshold_physical_runtime_bound ends hends hnoloop W hw
      penalty hpenalty law hm i j hij hsp hpp hambient k
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  have h := hbounds x hx
  simp only [heta] at h
  simpa only [hq] using h


/-- Expanded actual source pair-rate physical bound for m>=4;small source budgets are derived. -/
theorem edgeSubset_independent_expanded_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 4 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : k+1 ≤ 3*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            ((m : ℝ)^2/(1-p)^(m-2))*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0.le hp1.le
  have hsingle : law.weight {i} = p*(1-p)^(m-1) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight]
  have hpair : law.weight {i,j} = p^2*(1-p)^(m-2) := by
    simp [law,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
  have hsp : 0 < law.weight {i} := by rw [hsingle]; exact mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)
  have hpp : 0 < law.weight {i,j} := by rw [hpair]; exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hmin : min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} := by
    rw [hsingle,hpair]
    exact independent_singleton_pair_min (by omega) p hp0.le hhalf
  have hmass : law.weight {i} = law.weight {i,j}*((m : ℝ)-1) := by
    have he : p*((m : ℝ)-1) = 1-p := by
      dsimp only [p]
      field_simp
    rw [hsingle,hpair,show m-1 = (m-2)+1 by omega,pow_succ]
    rw [← he]
    ring
  have hks : s ≤ 3*((m : ℝ)-1) := by
    have hr : ((k+1 : ℕ) : ℝ) ≤ ((3*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ m by omega),
      Nat.cast_ofNat,Nat.cast_one,s] using hr
  have hbalance : law.weight {i,j}*s ≤ 3*law.weight {i} := by
    rw [hmass]
    calc
      _ ≤ law.weight {i,j}*(3*((m : ℝ)-1)) :=
        mul_le_mul_of_nonneg_left hks (law.weight_nonneg _)
      _ = _ := by ring
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      ((3*law.weight {i})/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hcoeff : (law.weight {i,j})⁻¹ = (m : ℝ)^2/(1-p)^(m-2) := by
    rw [hpair]
    dsimp only [p]
    simp only [one_div]
    rw [mul_inv_rev]
    simp only [inv_pow,inv_inv,div_eq_mul_inv]
    ring
  have hbudget : 6*law.weight {i}+law.weight {i,j} ≤ 1 := by
    by_cases h6 : 6 ≤ m
    · exact six_singleton_pair_mass_bound law h6 i j hij
    · have hcases : m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl <;> rw [hsingle,hpair] <;> norm_num [p]
  have hmargin := (three_singleton_rate_startup_margin_of_mass law i j hbudget
    ((k : ℝ)+1) hs).2
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_three_singleton_physical_of_startup_margin ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k hmargin
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  simpa only [heta,hcoeff] using hbounds x hx

/-- Expanded actual source pair-rate physical bound for m>=4;small source budgets are derived. -/
theorem edgeSubset_zeroToTwo_expanded_integer_threshold_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty) (hm : 4 ≤ m)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (k : ℕ) (hk : (k+1)*(3*m-2) ≤ 3*m*(m-1)) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    let p := 1/(m : ℝ)
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ x : BitString m, (edgeSubsetGraph ends x).IsTree →
          let R := if C x ≤ C o+k then 0 else
            q⁻¹*(1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*wmax)/((k : ℝ)+1)))
          runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
          runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
          (∫⁻ path : ℕ → (BitString m × BitString m),
            transitionTrajectoryFirstHittingTime
              {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
            ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
            if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let w := fun i => (W i : ℝ)
  let p := 1/(m : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmR
  have hp0 : 0 < p := one_div_pos.mpr hm0
  have hhalf : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hmR
  have hp1 : p < 1 := hhalf.trans_lt (by norm_num)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; norm_num [i,j] at hv
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0.le hp1.le
  let q := p^2*(1-p)^(m-2)+(1-p)^m*(2/((m : ℝ)*((m : ℝ)-1)))
  obtain ⟨hsingle,hpair,hmin⟩ := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min (by omega) i j hij
  change law.weight {i} = (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) at hsingle
  change law.weight {i,j} = (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) at hpair
  change min (law.weight {i}) (law.weight {i,j}) = law.weight {i,j} at hmin
  have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
    (m := m) (by omega) p hp0.le hp1.le).2 hp0 hp1
  have hsp : 0 < law.weight {i} := hpositive {i} (by simp)
  have hpp : 0 < law.weight {i,j} := hpositive {i,j} (by simp)
  have hpoly : ((k : ℝ)+1)*(3*(m : ℝ)-2) ≤ 3*(m : ℝ)*((m : ℝ)-1) := by
    have h3 : 2 ≤ 3*m := by omega
    have h1 : 1 ≤ m := by omega
    have hr : (((k+1)*(3*m-2) : ℕ) : ℝ) ≤ ((3*m*(m-1) : ℕ) : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h3,Nat.cast_sub h1,Nat.cast_ofNat,Nat.cast_one] using hr
  have hfrac : ((3*(m : ℝ)-2)/(m : ℝ)^3)*s ≤ 3*(((m : ℝ)-1)/(m : ℝ)^2) := by
    have hr := div_le_div_of_nonneg_right hpoly (pow_nonneg hm0.le 3)
    have he : (3*(m : ℝ)*((m : ℝ)-1))/(m : ℝ)^3 = 3*(((m : ℝ)-1)/(m : ℝ)^2) := by
      field_simp [hm0.ne']
    rw [he] at hr
    change ((3*(m : ℝ)-2)/(m : ℝ)^3)*((k : ℝ)+1) ≤ 3*(((m : ℝ)-1)/(m : ℝ)^2)
    calc
      _ = (((k : ℝ)+1)*(3*(m : ℝ)-2))/(m : ℝ)^3 := by ring
      _ ≤ _ := hr
  have hbalance : law.weight {i,j}*s ≤ 3*law.weight {i} := by
    rw [hsingle,hpair]
    calc
      ((1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3))*s =
          (1-p)^(m-2)*(((3*(m : ℝ)-2)/(m : ℝ)^3)*s) := by ring
      _ ≤ (1-p)^(m-2)*(3*(((m : ℝ)-1)/(m : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1.le) _)
      _ = _ := by ring
  have heta : min (min (law.weight {i}) (law.weight {i,j}))
      ((3*law.weight {i})/((k : ℝ)+1)) = law.weight {i,j} := by
    rw [hmin]
    exact min_eq_left ((le_div_iff₀ hs).mpr hbalance)
  have hq : law.weight {i,j} = q := by
    have h := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
      (m := m) (by omega) p hp0.le hp1.le).1 {i,j}
    change law.weight {i,j} = _ at h
    simpa only [Finset.card_pair hij,show ¬ (2 : ℕ) = 0 from by decide,if_false,if_true] using h
  have hbudget : 6*law.weight {i}+law.weight {i,j} ≤ 1 := by
    by_cases h6 : 6 ≤ m
    · exact six_singleton_pair_mass_bound law h6 i j hij
    · have hcases : m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl <;> rw [hsingle,hpair] <;> norm_num [p]
  have hmargin := (three_singleton_rate_startup_margin_of_mass law i j hbudget
    ((k : ℝ)+1) hs).2
  obtain ⟨o,ho,hopt,wmax,hatt,hmax,hbounds⟩ :=
    edgeSubset_three_singleton_physical_of_startup_margin ends hends hnoloop W hw
      penalty hpenalty law i j hij hsp hpp hambient k hmargin
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro x hx
  have h := hbounds x hx
  simp only [heta] at h
  simpa only [hq] using h


private noncomputable def finiteTreeBoundaryBudget {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (T : Set α) (q : ℝ) (B : α → ℝ) : ℕ → α → ℝ
  | 0,z => if z ∈ T then B z else 0
  | N+1,z => if z ∈ T then B z else
      q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z

private theorem finiteTreeBoundaryBudget_occupation_identity {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (T : Set α) (q : ℝ) (B : α → ℝ) :
    let K := fun (f : α → ℝ) z => if z ∈ T then 0 else expectedValueAfter P f z
    let H := fun z => if z ∈ T then 0 else B z
    let D := fun z => if z ∈ T then 0 else driftAt P B z-q
    ∀ N z, B z-finiteTreeBoundaryBudget P T q B N z =
      ((K^[N]) H) z+∑ r ∈ Finset.range N, ((K^[r]) D) z := by
  classical
  let K := fun (f : α → ℝ) z => if z ∈ T then 0 else expectedValueAfter P f z
  let H := fun z => if z ∈ T then 0 else B z
  let D := fun z => if z ∈ T then 0 else driftAt P B z-q
  change ∀ N z, B z-finiteTreeBoundaryBudget P T q B N z =
    ((K^[N]) H) z+∑ r ∈ Finset.range N, ((K^[r]) D) z
  intro N
  induction N with
  | zero =>
    intro z
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty,
      add_zero, finiteTreeBoundaryBudget, H]
    split_ifs <;> ring
  | succ N ih =>
    intro z
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    by_cases hz : z ∈ T
    · simp [K,D,finiteTreeBoundaryBudget,hz]
    · have he : expectedValueAfter P (fun y => B y-finiteTreeBoundaryBudget P T q B N y) z =
          expectedValueAfter P (fun y => ((K^[N]) H) y+
            ∑ r ∈ Finset.range N, ((K^[r]) D) y) z := by
        congr 1
        funext y
        exact ih y
      simp only [expectedValueAfter,mul_sub,mul_add,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,Finset.mul_sum] at he
      rw [Finset.sum_comm] at he
      simp only [K,D,finiteTreeBoundaryBudget,if_neg hz,driftAt]
      change B z-(q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z) =
        expectedValueAfter P ((K^[N]) H) z+
          ((∑ r ∈ Finset.range N, expectedValueAfter P ((K^[r]) D) z)+
          (B z-expectedValueAfter P B z-q))
      simp only [expectedValueAfter]
      linarith only [he]

private theorem finiteTreeBoundaryBudget_shift_le {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (hP : IsStochastic P) (T : Set α)
    (q : ℝ) (F G : α → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hFG : ∀ z, z ∈ T → F z ≤ G z+L) :
    ∀ N z, finiteTreeBoundaryBudget P T q F N z ≤
      finiteTreeBoundaryBudget P T q G N z+L := by
  intro N
  induction N with
  | zero =>
    intro z
    by_cases hz : z ∈ T
    · simpa only [finiteTreeBoundaryBudget,if_pos hz] using hFG z hz
    · simpa only [finiteTreeBoundaryBudget,if_neg hz,zero_add] using hL
  | succ N ih =>
    intro z
    by_cases hz : z ∈ T
    · simpa only [finiteTreeBoundaryBudget,if_pos hz] using hFG z hz
    · have h := expectedValueAfter_mono P hP
        (finiteTreeBoundaryBudget P T q F N)
        (fun y => finiteTreeBoundaryBudget P T q G N y+L) (fun y => ih y) z
      rw [expectedValueAfter_add,expectedValueAfter_const P hP L] at h
      simp only [finiteTreeBoundaryBudget,if_neg hz]
      linarith only [h]

private theorem attained_tree_boundary_shift (s b g : ℝ)
    (hs : 0 < s) (hsb : s ≤ b) (hcut : g < s ↔ g < b) :
    (if g < s then 0 else 1+Real.log (g/s)) ≤
      (if g < b then 0 else 1+Real.log (g/b))+Real.log (b/s) ∧
    (b ≤ g → (if g < s then 0 else 1+Real.log (g/s)) =
      (if g < b then 0 else 1+Real.log (g/b))+Real.log (b/s)) := by
  have hb : 0 < b := lt_of_lt_of_le hs hsb
  have hL : 0 ≤ Real.log (b/s) :=
    Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using hsb))
  have hid (hg : b ≤ g) :
      (if g < s then 0 else 1+Real.log (g/s)) =
      (if g < b then 0 else 1+Real.log (g/b))+Real.log (b/s) := by
    have hg0 : 0 < g := lt_of_lt_of_le hb hg
    rw [if_neg (not_lt.mpr (hsb.trans hg)),if_neg (not_lt.mpr hg)]
    rw [Real.log_div hg0.ne' hs.ne',Real.log_div hg0.ne' hb.ne',
      Real.log_div hb.ne' hs.ne']
    ring
  refine ⟨?_,hid⟩
  by_cases hg : g < s
  · rw [if_pos hg,if_pos (hcut.mp hg),zero_add]
    exact hL
  · exact (hid (not_lt.mp (fun h => hg (hcut.mpr h)))).le

/-- Finite Bellman budget for a positive TREE return in the original selected
kernel. The horizon is N+1 selected transitions;initial fitness evaluation is
not included. It retains all mutation radii and the literal TREE boundary.
This analysis object does not assert an excursion-charge upper bound. -/
noncomputable def edgeSubset_positiveTreeReturnBudget
    {V : Type*} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
    (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m)
    (o : BitString m) (s : ℝ) (N : ℕ) (x : BitString m) : ℝ :=
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let B := fun z => if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)
  law.weight {i,j}+expectedValueAfter P
    (finiteTreeBoundaryBudget P T (law.weight {i,j}) B N) x

/-- Exact finite occupation accounting for the actual positive TREE-return
budget. The killed operator stops only at literal TREE entry; the terminal
nonreturn boundary and signed cyclic contributions are retained. This identity
asserts no charge bound and requires no algorithm-specific drift hypothesis. -/
theorem edgeSubset_positiveTreeReturnBudget_occupation_identity
    {V : Type*} {m : ℕ} (ends : Fin m → V × V) (w : Fin m → ℝ)
    (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m)
    (o : BitString m) (s : ℝ) (N : ℕ) (x : BitString m) :
    let C := fun z : BitString m => ∑ r, if z r then w r else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
    let B := fun z => if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)
    let q := law.weight {i,j}
    let K := fun (f : BitString m → ℝ) z => if z ∈ T then 0 else expectedValueAfter P f z
    let H := fun z => if z ∈ T then 0 else B z
    let D := fun z => if z ∈ T then 0 else driftAt P B z-q
    B x-edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N x =
      driftAt P B x-q+expectedValueAfter P ((K^[N]) H) x+
        ∑ r ∈ Finset.range N, expectedValueAfter P ((K^[r]) D) x := by
  classical
  let C := fun z : BitString m => ∑ r, if z r then w r else 0
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let B := fun z => if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)
  let q := law.weight {i,j}
  let K := fun (f : BitString m → ℝ) z => if z ∈ T then 0 else expectedValueAfter P f z
  let H := fun z => if z ∈ T then 0 else B z
  let D := fun z => if z ∈ T then 0 else driftAt P B z-q
  change B x-(q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) x) =
    driftAt P B x-q+expectedValueAfter P ((K^[N]) H) x+
      ∑ r ∈ Finset.range N, expectedValueAfter P ((K^[r]) D) x
  have he : expectedValueAfter P (fun y => B y-finiteTreeBoundaryBudget P T q B N y) x =
      expectedValueAfter P (fun y => ((K^[N]) H) y+
        ∑ r ∈ Finset.range N, ((K^[r]) D) y) x := by
    congr 1
    funext y
    exact finiteTreeBoundaryBudget_occupation_identity P T q B N y
  simp only [expectedValueAfter,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum] at he
  rw [Finset.sum_comm] at he
  simp only [driftAt,expectedValueAfter]
  linarith only [he]

/-- The actual finite TREE-return defect at a natural threshold is no larger
than at the next attained integer TREE gap. The optimizer and attained gap
are constructed internally. No excursion charge,drift,rank or return-mean
hypothesis is supplied;the substantive charge at attained gaps remains open. -/
theorem edgeSubset_exists_attained_tree_return_budget_comparison
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (penalty : ℝ) (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) :
    let w := fun r => (W r : ℝ)
    let C := fun z : BitString m => ∑ r, if z r then w r else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ (k : ℕ) (x : BitString m), (edgeSubsetGraph ends x).IsTree →
        C o+k < C x →
        ∃ b : ℕ, k+1 ≤ b ∧ (b : ℝ) ≤ C x-C o ∧
          (∃ z, (edgeSubsetGraph ends z).IsTree ∧ C z-C o = (b : ℝ)) ∧
          (∀ z, (edgeSubsetGraph ends z).IsTree →
            (C z-C o < (k : ℝ)+1 ↔ C z-C o < (b : ℝ))) ∧
          ∀ N : ℕ,
            edgeSubset_positiveTreeReturnBudget ends w penalty law i j o ((k : ℝ)+1) N x-
              (1+Real.log ((C x-C o)/((k : ℝ)+1))) ≤
            edgeSubset_positiveTreeReturnBudget ends w penalty law i j o (b : ℝ) N x-
              (1+Real.log ((C x-C o)/(b : ℝ))) := by
  classical
  let w := fun r => (W r : ℝ)
  let C := fun z : BitString m => ∑ r, if z r then w r else 0
  let I := fun z : BitString m => ∑ r, if z r then W r else 0
  have hwR : ∀ r, 0 < w r := by
    intro r
    change (0 : ℝ) < (W r : ℝ)
    exact_mod_cast hw r
  have hIcast (z : BitString m) : (I z : ℝ) = C z := by
    dsimp only [I,C,w]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hz : z r = true <;> simp [hz]
  obtain ⟨o,ho,hmin,hlevels⟩ :=
    edgeSubset_exists_minimum_tree_attainable_thresholds ends w hwR hambient
  refine ⟨o,ho,hmin,?_⟩
  intro k x hx hbad
  obtain hall | ⟨a,hka,⟨z,hz,hza⟩,hagree⟩ := hlevels (k : ℝ) (Nat.cast_nonneg k)
  · have h := hall x hx
    change C x-C o ≤ (k : ℝ) at h
    linarith only [h,hbad]
  let b := (I z-I o).toNat
  have hInt : 0 ≤ I z-I o := by
    have hR : (0 : ℝ) ≤ ((I z-I o : ℤ) : ℝ) := by
      rw [Int.cast_sub,hIcast z,hIcast o]
      exact sub_nonneg.mpr (hmin z hz.connected)
    exact_mod_cast hR
  have hbcast : (b : ℝ) = a := by
    have he := Int.toNat_of_nonneg hInt
    have hr := congrArg (fun t : ℤ => (t : ℝ)) he
    have ht : (b : ℝ) = C z-C o := by
      simpa only [b,Int.cast_natCast,Int.cast_sub,hIcast] using hr
    exact ht.trans hza
  let s := (k : ℝ)+1
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsb : s ≤ (b : ℝ) := by
    have h := integer_edgeCost_gap_ge_succ W z o k (by
      change (k : ℝ) < C z-C o
      rw [hza]
      exact hka)
    change s ≤ C z-C o at h
    rwa [hza,← hbcast] at h
  have hbn : k+1 ≤ b := by
    have h : ((k+1 : ℕ) : ℝ) ≤ b := by simpa only [Nat.cast_add,Nat.cast_one,s] using hsb
    exact_mod_cast h
  have hbx : (b : ℝ) ≤ C x-C o := by
    rw [hbcast]
    have hn : ¬ C x-C o ≤ (k : ℝ) := by linarith only [hbad]
    exact le_of_not_gt (fun h => hn ((hagree x hx).mpr h))
  have hcut (t : BitString m) (ht : (edgeSubsetGraph ends t).IsTree) :
      C t-C o < s ↔ C t-C o < (b : ℝ) := by
    rw [hbcast]
    have hkcut : C t-C o < s ↔ C t-C o ≤ (k : ℝ) := by
      constructor
      · intro h
        by_contra hn
        have hgap := integer_edgeCost_gap_ge_succ W t o k (by
          change (k : ℝ) < C t-C o
          exact lt_of_not_ge hn)
        change s ≤ C t-C o at hgap
        exact (not_lt_of_ge hgap) h
      · intro h
        dsimp only [s]
        linarith only [h]
    exact hkcut.trans (hagree t ht)
  refine ⟨b,hbn,hbx,⟨z,hz,hza.trans hbcast.symm⟩,hcut,?_⟩
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let T : Set (BitString m) := {t | (edgeSubsetGraph ends t).IsTree}
  let Bs := fun t : BitString m => if C t-C o < s then 0 else 1+Real.log ((C t-C o)/s)
  let Bb := fun t : BitString m => if C t-C o < (b : ℝ) then 0 else 1+Real.log ((C t-C o)/(b : ℝ))
  let L := Real.log ((b : ℝ)/s)
  have hP : IsStochastic P := law.transition_stochastic _
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using hsb))
  have hshift (t : BitString m) (ht : t ∈ T) : Bs t ≤ Bb t+L :=
    (attained_tree_boundary_shift s (b : ℝ) (C t-C o) hs hsb (hcut t ht)).1
  have hiter := finiteTreeBoundaryBudget_shift_le P hP T (law.weight {i,j}) Bs Bb L hL hshift
  have hxshift : Bs x = Bb x+L :=
    (attained_tree_boundary_shift s (b : ℝ) (C x-C o) hs hsb (hcut x hx)).2 hbx
  have hxs : ¬ C x-C o < s := not_lt.mpr (hsb.trans hbx)
  have hxb : ¬ C x-C o < (b : ℝ) := not_lt.mpr hbx
  have hxidentity : 1+Real.log ((C x-C o)/s) =
      (1+Real.log ((C x-C o)/(b : ℝ)))+L := by
    simpa only [Bs,Bb,if_neg hxs,if_neg hxb] using hxshift
  intro N
  have he := expectedValueAfter_mono P hP
    (finiteTreeBoundaryBudget P T (law.weight {i,j}) Bs N)
    (fun t => finiteTreeBoundaryBudget P T (law.weight {i,j}) Bb N t+L)
    (fun t => hiter N t) x
  rw [expectedValueAfter_add,expectedValueAfter_const P hP L] at he
  change law.weight {i,j}+expectedValueAfter P
      (finiteTreeBoundaryBudget P T (law.weight {i,j}) Bs N) x-
        (1+Real.log ((C x-C o)/s)) ≤
    law.weight {i,j}+expectedValueAfter P
      (finiteTreeBoundaryBudget P T (law.weight {i,j}) Bb N) x-
        (1+Real.log ((C x-C o)/(b : ℝ)))
  linarith only [he,hxidentity]



private theorem oneHeavy_cost_formula {m : ℕ} (e : Fin m) (H : ℤ)
    (z : BitString m) :
    (∑ k, if z k then ((if k = e then H else 1 : ℤ) : ℝ) else 0) =
      (oneCount z : ℝ)+(if z e then (H : ℝ)-1 else 0) := by
  classical
  have ht (k : Fin m) :
      (if z k then ((if k = e then H else 1 : ℤ) : ℝ) else 0) =
        (bitValue (z k) : ℝ)+(if k = e then (if z e then (H : ℝ)-1 else 0) else 0) := by
    by_cases hk : k = e
    · subst k; cases z e <;> simp [bitValue]
    · cases z k <;> simp [hk,bitValue]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp [oneCount,Nat.cast_sum]

private theorem finiteTreeBoundaryBudget_le_on_support {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (hP : IsStochastic P) (T S : Set α)
    (q : ℝ) (B U : α → ℝ)
    (hU : ∀ z ∈ S, 0 ≤ U z)
    (hboundary : ∀ z ∈ S, z ∈ T → B z ≤ U z)
    (hsupport : ∀ z ∈ S, ∀ y, P z y ≠ 0 → y ∈ S)
    (hstep : ∀ z ∈ S, z ∉ T → q+expectedValueAfter P U z ≤ U z) :
    ∀ N z, z ∈ S → finiteTreeBoundaryBudget P T q B N z ≤ U z := by
  intro N
  induction N with
  | zero =>
    intro z hz
    by_cases ht : z ∈ T
    · simpa only [finiteTreeBoundaryBudget,if_pos ht] using hboundary z hz ht
    · simpa only [finiteTreeBoundaryBudget,if_neg ht] using hU z hz
  | succ N ih =>
    intro z hz
    by_cases ht : z ∈ T
    · simpa only [finiteTreeBoundaryBudget,if_pos ht] using hboundary z hz ht
    · have he : expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z ≤
          expectedValueAfter P U z := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hp : P z y = 0
        · simp only [hp,zero_mul,le_refl]
        · exact mul_le_mul_of_nonneg_left (ih y (hsupport z hz y hp)) (hP.1 z y)
      simp only [finiteTreeBoundaryBudget,if_neg ht]
      have hs := hstep z hz ht
      linarith only [he,hs]

private theorem edgeSubset_oneHeavy_tree_return_charge_core
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (e : Fin m) (H : ℤ) (hH : (m : ℤ) < H)
    (hwithout : (edgeSubsetGraph ends (fun k => decide (k ≠ e))).Connected)
    (penalty : ℝ)
    (hpenalty : (∑ k, ((if k = e then H else 1 : ℤ) : ℝ)) < penalty)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j)
    (hsingle : 0 < law.weight {i}) (hpair : 0 < law.weight {i,j})
    (hbudget : law.weight {i,j}*((m : ℝ)-1) ≤ 3*law.weight {i}) :
    let w := fun k => ((if k = e then H else 1 : ℤ) : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧ o e = false ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ (s : ℝ), 0 < s → s ≤ (H : ℝ)-1 →
      ∀ (x : BitString m), (edgeSubsetGraph ends x).IsTree → x e = true →
      ∀ N : ℕ, edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N x ≤
        1+Real.log (((H : ℝ)-1)/s) := by
  classical
  let W : Fin m → ℤ := fun k => if k = e then H else 1
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let ν := Nat.card V-1
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le e.val) e.isLt
  have hHone : (1 : ℤ) < H := by omega
  have hw : ∀ k, 0 < W k := by intro k; dsimp only [W]; split_ifs <;> omega
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  have hformula (z : BitString m) : C z = (oneCount z : ℝ)+(if z e then (H : ℝ)-1 else 0) :=
    oneHeavy_cost_formula e H z
  have hcount (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : ν ≤ oneCount z := by
    have hc := hz.card_vert_le_card_edgeSet_add_one
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc
    dsimp only [ν]
    omega
  have htreecount (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : oneCount z = ν := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hz).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc
    dsimp only [ν]
    omega
  have htreecost (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) :
      C z = (ν : ℝ)+(if z e then (H : ℝ)-1 else 0) := by
    rw [hformula,htreecount z hz]
  have hgap (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : (ν : ℝ) ≤ C z := by
    have hc : (ν : ℝ) ≤ oneCount z := by exact_mod_cast hcount z hz
    rw [hformula]
    have hHR : (1 : ℝ) < H := by exact_mod_cast hHone
    split_ifs <;> linarith only [hc,hHR]
  obtain ⟨o,hosub,ho,_⟩ := edgeSubset_exists_tree_with_extra_deletion_surplus
    ends w hwR penalty (fun k => decide (k ≠ e)) hwithout
  have hoe : o e = false := by
    cases he : o e
    · rfl
    · have hh := hosub e he; simp at hh
  have hco : C o = (ν : ℝ) := by rw [htreecost o ho,hoe]; simp
  refine ⟨o,ho,hoe,?_,?_⟩
  · intro z hz
    change C o ≤ C z
    rw [hco]
    exact hgap z hz
  intro s hs hsH x hx hxe N
  let q := law.weight {i,j}
  let a := q/(3*law.weight {i})
  let B := 1+Real.log (((H : ℝ)-1)/s)
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let S : Set (BitString m) := {z | (edgeSubsetGraph ends z).Connected ∧
    (z e = false ∨ (edgeSubsetGraph ends z).IsTree)}
  let U := fun z : BitString m => if z e then B else a*(C z-(ν : ℝ))
  let boundary := fun z : BitString m =>
    if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)
  have hq : 0 < q := hpair
  have hden : 0 < 3*law.weight {i} := by positivity
  have ha : 0 < a := div_pos hq hden
  have hB : 1 ≤ B := by
    have hl := Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using hsH))
    dsimp only [B]; linarith
  have hcostsel (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) (M : MutationMask m) :
      (edgeSubsetGraph ends (selectedAfterMask fit z M)).Connected ∧
      C (selectedAfterMask fit z M) ≤ C z :=
    edgeSubset_selected_connected_cost_le ends w (fun k => (hwR k).le) penalty hpenalty z hz M
  have habsent (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected)
      (he : z e = false) (M : MutationMask m) :
      selectedAfterMask fit z M e = false := by
    have hc := (hcostsel z hz M).2
    have hcz : C z ≤ (m : ℝ) := by rw [hformula,he]; simpa using (show (oneCount z : ℝ) ≤ m by exact_mod_cast oneCount_le z)
    cases hy : selectedAfterMask fit z M e
    · rfl
    · have hcy := hformula (selectedAfterMask fit z M)
      rw [hy] at hcy
      have hcycount : 1 ≤ oneCount (selectedAfterMask fit z M) := by
        have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (bitValue (selectedAfterMask fit z M k))) (Finset.mem_univ e)
        simpa [oneCount,hy] using hle
      have hcr : (1 : ℝ) ≤ oneCount (selectedAfterMask fit z M) := by exact_mod_cast hcycount
      have hHR : (m : ℝ) < H := by exact_mod_cast hH
      simp only [if_true] at hcy
      linarith only [hc,hcz,hcy,hcr,hHR]
  have hSnext (z : BitString m) (hz : z ∈ S) (M : MutationMask m) :
      selectedAfterMask fit z M ∈ S := by
    let y := selectedAfterMask fit z M
    have hy := hcostsel z hz.1 M
    refine ⟨hy.1,?_⟩
    by_cases he : y e = false
    · exact Or.inl he
    · right
      have hye : y e = true := by
        cases hh : y e
        · exact False.elim (he hh)
        · rfl
      have hze : z e = true := by
        cases hh : z e
        · exact False.elim (he (habsent z hz.1 hh M))
        · rfl
      have hzt : (edgeSubsetGraph ends z).IsTree := hz.2.resolve_left (by simp [hze])
      have hcy : C y = (oneCount y : ℝ)+((H : ℝ)-1) := by simpa only [hye,if_true] using hformula y
      have hcz : C z = (ν : ℝ)+((H : ℝ)-1) := by simpa only [hze,if_true] using htreecost z hzt
      have hleR : (oneCount y : ℝ) ≤ ν := by linarith only [hy.2,hcy,hcz]
      have hle : oneCount y ≤ ν := by exact_mod_cast hleR
      have hceq : oneCount y = ν := le_antisymm hle (hcount y hy.1)
      apply SimpleGraph.isTree_iff_connected_and_card.mpr
      refine ⟨hy.1,?_⟩
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,hceq]
      have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hzt).2
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,htreecount z hzt] at hcard
      exact hcard
  have hUbound (z : BitString m) (hz : z ∈ S) : 0 ≤ U z ∧ U z ≤ B := by
    by_cases he : z e = true
    · simp only [U,he,if_true]
      exact ⟨(by linarith only [hB]),le_rfl⟩
    · have he0 : z e = false := by
        cases hh : z e
        · rfl
        · exact False.elim (he hh)
      have hcntlt : oneCount z < m := by
        by_contra hn
        have heq : oneCount z = m := le_antisymm (oneCount_le z) (not_lt.mp hn)
        have hzero : zeroCount z = 0 := by have := oneCount_add_zeroCount z; omega
        have hfull := (zeroCount_eq_zero_iff_allOnes z).mp hzero
        have he1 : z e = true := by rw [hfull]; rfl
        simp [he0] at he1
      have hcostcap : C z-(ν : ℝ) ≤ (m : ℝ)-1 := by
        have hc : (oneCount z : ℝ)+1 ≤ m := by exact_mod_cast hcntlt
        have hν : (0 : ℝ) ≤ ν := by positivity
        rw [hformula,he0]; simp only [Bool.false_eq_true,if_false,add_zero]
        linarith only [hc,hν]
      have hprod : a*((m : ℝ)-1) ≤ 1 := by
        change (q/(3*law.weight {i}))*((m : ℝ)-1) ≤ 1
        rw [div_mul_eq_mul_div]
        exact (div_le_one hden).mpr hbudget
      have hu1 : U z ≤ 1 := by
        simp only [U,he0,Bool.false_eq_true,if_false]
        calc
          a*(C z-(ν : ℝ)) ≤ a*((m : ℝ)-1) := mul_le_mul_of_nonneg_left hcostcap ha.le
          _ ≤ 1 := hprod
      refine ⟨?_,hu1.trans hB⟩
      simp only [U,he0,Bool.false_eq_true,if_false]
      exact mul_nonneg ha.le (sub_nonneg.mpr (hgap z hz.1))
  have hboundary (z : BitString m) (hz : z ∈ S) (ht : z ∈ T) : boundary z = U z := by
    have hc := htreecost z ht
    change (if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)) = U z
    rw [hco]
    cases he : z e
    · have hcz : C z = (ν : ℝ) := by simpa only [he,Bool.false_eq_true,if_false,add_zero] using hc
      simp [U,he,hcz,hs]
    · have hcz : C z-(ν : ℝ) = (H : ℝ)-1 := by
        simp only [he,if_true] at hc
        linarith only [hc]
      simp only [U,he,if_true,hcz,if_neg (not_lt.mpr hsH)]
      rfl
  have hexp (F : BitString m → ℝ) (z : BitString m) :
      F z-expectedValueAfter P F z =
        ∑ M, law.weight M*(F z-F (selectedAfterMask fit z M)) := by
    change F z-(∑ y, pushforwardWeight law.weight (selectedAfterMask fit z) y*F y) = _
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hcyclic (z : BitString m) (hz : z ∈ S) (ht : z ∉ T) :
      q+expectedValueAfter P U z ≤ U z := by
    have he : z e = false := hz.2.resolve_right ht
    have hcycle : ¬ (edgeSubsetGraph ends z).IsAcyclic := fun hc => ht ⟨hz.1,hc⟩
    have hd := edgeSubset_cyclic_integer_weight_drift_ge_three_singletons ends W hw penalty hpenalty law i z hz.1 hcycle
    change 3*law.weight {i} ≤ C z-expectedValueAfter P C z at hd
    have hu : U z-expectedValueAfter P U z = a*(C z-expectedValueAfter P C z) := by
      rw [hexp U z,hexp C z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      simp only [U,he,Bool.false_eq_true,if_false,habsent z hz.1 he M]
      ring
    have hscale := mul_le_mul_of_nonneg_left hd ha.le
    have heq : a*(3*law.weight {i}) = q := by dsimp only [a]; field_simp [hden.ne']
    rw [heq,← hu] at hscale
    linarith only [hscale]
  have hsupport (z : BitString m) (hz : z ∈ S) (y : BitString m) (hp : P z y ≠ 0) : y ∈ S := by
    by_contra hn
    apply hp
    change ∑ M, (if selectedAfterMask fit z M = y then law.weight M else 0) = 0
    apply Finset.sum_eq_zero
    intro M _
    have hne : selectedAfterMask fit z M ≠ y := by
      intro heq
      exact hn (heq ▸ hSnext z hz M)
    exact if_neg hne
  have hiter := finiteTreeBoundaryBudget_le_on_support P (law.transition_stochastic fit) T S q boundary U
    (fun z hz => (hUbound z hz).1) (fun z hz ht => (hboundary z hz ht).le) hsupport hcyclic
  have hxS : x ∈ S := ⟨hx.connected,Or.inr hx⟩
  obtain ⟨f,_hof,hxf,hfe,hftree⟩ := edgeSubset_tree_exists_pair_exchange ends hends hnoloop x o hx ho.connected e hxe hoe
  have hpweight : law.weight {e,f} = q := law.card_invariant (by simp [Finset.card_pair hfe.symm,Finset.card_pair hij])
  let y := mutateWithMask x {e,f}
  have hye : y e = false := by simp [y,mutateWithMask,hxe]
  have hycost : C y < C x := by
    have hc1 := htreecost y hftree
    have hc2 := htreecost x hx
    rw [hye] at hc1
    rw [hxe] at hc2
    simp only [Bool.false_eq_true,if_false,add_zero,if_true] at hc1 hc2
    have hHR : (1 : ℝ) < H := by exact_mod_cast hHone
    linarith only [hc1,hc2,hHR]
  have hsel : selectedAfterMask fit x {e,f} = y := by
    apply elitistSelect_of_accepts
    have hxcomp : Nat.card (edgeSubsetGraph ends x).ConnectedComponent = 1 := by
      letI := hx.connected.nonempty
      exact Nat.card_eq_one_iff_unique.mpr ⟨hx.connected.preconnected.subsingleton_connectedComponent,inferInstance⟩
    have hycomp : Nat.card (edgeSubsetGraph ends y).ConnectedComponent = 1 := by
      letI := hftree.connected.nonempty
      exact Nat.card_eq_one_iff_unique.mpr ⟨hftree.connected.preconnected.subsingleton_connectedComponent,inferInstance⟩
    change -(penalty*Nat.card (edgeSubsetGraph ends x).ConnectedComponent+C x) ≤
      -(penalty*Nat.card (edgeSubsetGraph ends y).ConnectedComponent+C y)
    rw [hxcomp,hycomp]
    linarith only [hycost]
  have hxU : U x = B := by simp only [U,hxe,if_true]
  have hyU : U y = 0 := by
    have hc := htreecost y hftree
    simp only [hye,Bool.false_eq_true,if_false,add_zero] at hc
    simp only [U,hye,Bool.false_eq_true,if_false,hc,sub_self,mul_zero]
  have htreegain : q ≤ U x-expectedValueAfter P U x := by
    rw [hexp U x]
    have hn (M : MutationMask m) : 0 ≤ law.weight M*(U x-U (selectedAfterMask fit x M)) :=
      mul_nonneg (law.weight_nonneg M) (sub_nonneg.mpr (by rw [hxU]; exact (hUbound _ (hSnext x hxS M)).2))
    have hsingleTerm := Finset.single_le_sum (s := Finset.univ) (f := fun M => law.weight M*(U x-U (selectedAfterMask fit x M))) (fun M _ => hn M) (Finset.mem_univ {e,f})
    rw [hsel,hxU,hyU,sub_zero,hpweight] at hsingleTerm
    have hqB := mul_le_mul_of_nonneg_left hB hq.le
    simp only [mul_one] at hqB
    simpa only [hxU] using hqB.trans hsingleTerm
  have hE : expectedValueAfter P (finiteTreeBoundaryBudget P T q boundary N) x ≤ expectedValueAfter P U x := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hp : P x z = 0
    · simp only [hp,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (hiter N z (hsupport x hxS z hp)) ((law.transition_stochastic fit).1 x z)
  change q+expectedValueAfter P (finiteTreeBoundaryBudget P T q boundary N) x ≤ B
  rw [← hxU]
  linarith only [hE,htreegain]




/-- Actual positive TREE-return log charge for the one-heavy-edge family,
under either original standard named mutation law. The optimizer is
constructed;no cleanup,drift,continuation or charge oracle is assumed. -/
theorem edgeSubset_standard_oneHeavy_tree_return_charge
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hm : 4 ≤ m) (e : Fin m) (H : ℤ) (hH : (m : ℤ) < H)
    (hwithout : (edgeSubsetGraph ends (fun k => decide (k ≠ e))).Connected)
    (penalty : ℝ)
    (hpenalty : (∑ k, ((if k = e then H else 1 : ℤ) : ℝ)) < penalty)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrate : p = 1/(m : ℝ))
    (law : StaticUnaryUnbiasedMutation m)
    (hstandard : law = StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1 ∨
      law = StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1)
    (i j : Fin m) (hij : i ≠ j) :
    let w := fun k => ((if k = e then H else 1 : ℤ) : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧ o e = false ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ (s : ℝ), 0 < s → s ≤ (H : ℝ)-1 →
      ∀ (x : BitString m), (edgeSubsetGraph ends x).IsTree → x e = true →
      ∀ N : ℕ, edgeSubset_positiveTreeReturnBudget ends w penalty law i j o s N x ≤
        1+Real.log (((H : ℝ)-1)/s) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hp : 0 < p := by rw [hrate]; positivity
  have hplt : p < 1 := by
    have hh : p ≤ 1/2 := by
      rw [hrate]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hmR])
    exact hh.trans_lt (by norm_num)
  have hpos : 0 < law.weight {i} ∧ 0 < law.weight {i,j} ∧
      law.weight {i,j}*((m : ℝ)-1) ≤ 3*law.weight {i} := by
    rcases hstandard with rfl | rfl
    · have hsingle : (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i} =
          p*(1-p)^(m-1) := by simp [StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight]
      have hpair : (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i,j} =
          p^2*(1-p)^(m-2) := by simp [StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
      have hsp : 0 < (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i} := by
        rw [hsingle]; exact mul_pos hp (pow_pos (sub_pos.mpr hplt) _)
      have hpp : 0 < (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i,j} := by
        rw [hpair]; exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hplt) _)
      refine ⟨hsp,hpp,?_⟩
      have he : p*((m : ℝ)-1) = 1-p := by rw [hrate]; field_simp [hm0.ne']
      have heq : p^2*(1-p)^(m-2)*((m : ℝ)-1) = p*(1-p)^(m-1) := by
        rw [show m-1 = (m-2)+1 by omega,pow_succ,← he]
        ring
      rw [hpair,heq,hsingle]
      have hh : 0 ≤ p*(1-p)^(m-1) := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) _)
      linarith only [hh]
    · obtain ⟨hsingle,hpair,_⟩ :=
        StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min hm i j hij
      have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
        (m := m) (by omega) p hp0 hp1).2 hp hplt
      refine ⟨hpositive {i} (by simp),hpositive {i,j} (by simp),?_⟩
      have hsingle' : (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1).weight {i} =
          (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) := by
        subst p
        exact hsingle
      have hpair' : (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1).weight {i,j} =
          (1-p)^(m-2)*((3*(m : ℝ)-2)/(m : ℝ)^3) := by
        subst p
        exact hpair
      rw [hsingle',hpair']
      have hfrac : ((3*(m : ℝ)-2)/(m : ℝ)^3)*((m : ℝ)-1) ≤
          3*(((m : ℝ)-1)/(m : ℝ)^2) := by
        have he : ((3*(m : ℝ)-2)/(m : ℝ)^3)*((m : ℝ)-1) =
            3*(((m : ℝ)-1)/(m : ℝ)^2)-2*((m : ℝ)-1)/(m : ℝ)^3 := by
          field_simp [hm0.ne']
        rw [he]
        have hz : 0 ≤ 2*((m : ℝ)-1)/(m : ℝ)^3 := div_nonneg
          (mul_nonneg (by norm_num) (by linarith only [hmR])) (pow_nonneg hm0.le _)
        linarith only [hz]
      have hh := mul_le_mul_of_nonneg_left hfrac (pow_nonneg (sub_nonneg.mpr hp1) (m-2))
      nlinarith only [hh]
  exact edgeSubset_oneHeavy_tree_return_charge_core ends hends hnoloop e H hH hwithout
    penalty hpenalty law i j hij hpos.1 hpos.2.1 hpos.2.2


private theorem finiteTreeBoundaryBudget_runtime_bound {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (hP : IsStochastic P) (T S A : Set α)
    [DecidablePred (fun z => z ∈ A)] (q : ℝ) (hq : 0 < q) (B : α → ℝ)
    (hAT : A ⊆ T)
    (hB : ∀ z ∈ S, z ∈ T → 0 ≤ B z)
    (hsupport : ∀ z ∈ S, ∀ y, P z y ≠ 0 → y ∈ S)
    (hcharge : ∀ N z, z ∈ S → z ∈ T → z ∉ A →
      q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z ≤ B z) :
    ∀ x, x ∈ S → x ∈ T → runtimeSup P A x ≤ ENNReal.ofReal (B x/q) := by
  classical
  have hfinite : ∀ N z, z ∈ S →
      q*finiteHorizonRuntime P A N z ≤ finiteTreeBoundaryBudget P T q B N z := by
    intro N
    induction N with
    | zero =>
      intro z hz
      simp only [finiteHorizonRuntime_zero,mul_zero,finiteTreeBoundaryBudget]
      split_ifs with ht
      · exact hB z hz ht
      · exact le_rfl
    | succ N ih =>
      intro z hz
      by_cases ha : z ∈ A
      · rw [finiteHorizonRuntime_succ_of_mem P A N z ha]
        simp only [mul_zero,finiteTreeBoundaryBudget,if_pos (hAT ha)]
        exact hB z hz (hAT ha)
      · have he : expectedValueAfter P (fun y => q*finiteHorizonRuntime P A N y) z ≤
            expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hp : P z y = 0
          · simp only [hp,zero_mul,le_refl]
          · exact mul_le_mul_of_nonneg_left (ih y (hsupport z hz y hp)) (hP.1 z y)
        rw [expectedValueAfter_const_mul] at he
        rw [finiteHorizonRuntime_succ_of_not_mem P A N z ha]
        have hstep : q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z ≤
            finiteTreeBoundaryBudget P T q B (N+1) z := by
          by_cases ht : z ∈ T
          · simpa only [finiteTreeBoundaryBudget,if_pos ht] using hcharge N z hz ht ha
          · simp only [finiteTreeBoundaryBudget,if_neg ht,le_refl]
        nlinarith only [he,hstep]
  intro x hx ht
  unfold runtimeSup
  refine iSup_le ?_
  intro N
  apply ENNReal.ofReal_le_ofReal
  have h := hfinite N x hx
  have hr : finiteTreeBoundaryBudget P T q B N x = B x := by
    cases N <;> simp only [finiteTreeBoundaryBudget,if_pos ht]
  rw [hr] at h
  exact (le_div_iff₀ hq).mpr (by simpa only [mul_comm q] using h)

private theorem oneHeavy_source_startup_margin (ν H s q : ℝ)
    (hν : 3 ≤ ν) (hH : 1 < H) (hs : 0 < s) (hq : 0 < q) (hqone : q ≤ 1) :
    (1+Real.log ((H-1)/s))/q+1 ≤ (1+Real.log (ν*H/s))/q := by
  have hd : 0 < H-1 := sub_pos.mpr hH
  have hp : 0 < ν*H := mul_pos (by linarith only [hν]) (by linarith only [hH])
  have hratio : 3 ≤ ν*H/(H-1) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hν,hH]
  have hl : 1 < Real.log (ν*H/(H-1)) :=
    (Real.lt_log_iff_exp_lt (div_pos hp hd)).mpr (Real.exp_one_lt_three.trans_le hratio)
  have he : Real.log (ν*H/s) =
      Real.log ((H-1)/s)+Real.log (ν*H/(H-1)) := by
    rw [Real.log_div hp.ne' hs.ne',Real.log_div hd.ne' hs.ne',
      Real.log_div hp.ne' hd.ne']
    ring
  have hb : (1+Real.log ((H-1)/s))+q ≤ 1+Real.log (ν*H/s) := by
    linarith only [hl,hqone,he]
  have heq : (1+Real.log ((H-1)/s))/q+1 =
      ((1+Real.log ((H-1)/s))+q)/q := by field_simp [hq.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right hb hq.le

/-- Literal source-pair runtime and physical evaluation bounds for the
one-heavy-edge input family under both unchanged standard named laws.
The optimizer is constructed,all natural thresholds are retained,and active
initialization is absorbed in the published source envelope. -/
theorem edgeSubset_standard_oneHeavy_physical_runtime_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hm : 4 ≤ m) (e : Fin m) (H : ℤ) (hH : (m : ℤ) < H)
    (hwithout : (edgeSubsetGraph ends (fun k => decide (k ≠ e))).Connected)
    (penalty : ℝ)
    (hpenalty : (∑ k, ((if k = e then H else 1 : ℤ) : ℝ)) < penalty)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrate : p = 1/(m : ℝ))
    (law : StaticUnaryUnbiasedMutation m)
    (hstandard : law = StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1 ∨
      law = StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1)
    (i j : Fin m) (hij : i ≠ j) :
    let w := fun k => ((if k = e then H else 1 : ℤ) : ℝ)
    let C := fun z : BitString m => ∑ k, if z k then w k else 0
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let J := edgeSubset_queryTransition ends w penalty law
    let q := law.weight {i,j}
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧ o e = false ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∀ (k : ℕ) (x : BitString m), (edgeSubsetGraph ends x).IsTree →
        let R := if C x ≤ C o+k then 0 else
          (1+Real.log ((((Nat.card V-1 : ℕ) : ℝ)*(H : ℝ))/((k : ℝ)+1)))/q
        runtimeSup P {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k} x ≤ ENNReal.ofReal R ∧
        runtimeSup J {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) ≤ ENNReal.ofReal R ∧
        (∫⁻ path : ℕ → (BitString m × BitString m),
          transitionTrajectoryFirstHittingTime
            {a | (edgeSubsetGraph ends a.2).IsTree ∧ C a.2 ≤ C o+k} (x,x) path + 1
          ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
          if C x ≤ C o+k then 1 else ENNReal.ofReal R := by
  classical
  let W : Fin m → ℤ := fun k => if k = e then H else 1
  let w := fun k => (W k : ℝ)
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let P := law.transition (edgeSubsetFitness ends w penalty)
  let J := edgeSubset_queryTransition ends w penalty law
  let q := law.weight {i,j}
  let ν := Nat.card V-1
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hHone : (1 : ℤ) < H := by omega
  have hHR : (1 : ℝ) < H := by exact_mod_cast hHone
  have hw : ∀ k, 0 < W k := by intro k; dsimp only [W]; split_ifs <;> omega
  have hwR : ∀ k, 0 < w k := by
    intro k
    change (0 : ℝ) < (W k : ℝ)
    exact_mod_cast hw k
  have hp : 0 < p := by rw [hrate]; positivity
  have hplt : p < 1 := by
    have hh : p ≤ 1/2 := by
      rw [hrate]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hmR])
    exact hh.trans_lt (by norm_num)
  have hq : 0 < q := by
    rcases hstandard with rfl | rfl
    · change 0 < (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i,j}
      simp only [StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
      exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hplt) _)
    · exact (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
        (m := m) (by omega) p hp0 hp1).2 hp hplt {i,j} (by simp)
  have hqone : q ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := law.weight)
      (fun M _ => law.weight_nonneg M) (Finset.mem_univ {i,j})
    rwa [law.weight_sum] at h
  have hν : (3 : ℝ) ≤ ν := by
    let G := edgeSubsetGraph ends (allOnes m)
    have hcard : G.edgeFinset.card = m := by
      rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card]
      change Nat.card (edgeSubsetGraph ends (allOnes m)).edgeSet = m
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop,oneCount_allOnes]
    have hb := G.card_edgeFinset_le_card_choose_two
    rw [hcard] at hb
    have hv : 4 ≤ Fintype.card V := by
      by_contra hn
      have hl : Fintype.card V ≤ 3 := by omega
      have hc := Nat.choose_le_choose 2 hl
      norm_num at hc
      omega
    have hv' : 3 ≤ ν := by dsimp only [ν]; rw [Nat.card_eq_fintype_card]; omega
    exact_mod_cast hv'
  obtain ⟨o,ho,hoe,hopt,hcharges⟩ := edgeSubset_standard_oneHeavy_tree_return_charge
    ends hends hnoloop hm e H hH hwithout penalty hpenalty p hp0 hp1 hrate law hstandard i j hij
  have htreecost (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) :
      C z = (ν : ℝ)+(if z e then (H : ℝ)-1 else 0) := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hz).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc
    have hn : oneCount z = ν := by dsimp only [ν]; omega
    have hf : C z = (oneCount z : ℝ)+(if z e then (H : ℝ)-1 else 0) :=
      oneHeavy_cost_formula e H z
    rwa [hn] at hf
  have hco : C o = (ν : ℝ) := by rw [htreecost o ho,hoe]; simp
  refine ⟨o,ho,hoe,hopt,?_⟩
  intro k x hx
  let s := (k : ℝ)+1
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let S : Set (BitString m) := {z | (edgeSubsetGraph ends z).Connected}
  let A : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree ∧ C z ≤ C o+k}
  let B := fun z : BitString m => if C z-C o < s then 0 else 1+Real.log ((C z-C o)/s)
  let Rsource := (1+Real.log ((ν : ℝ)*(H : ℝ)/s))/q
  let R := if C x ≤ C o+k then 0 else Rsource
  have hs : 0 < s := by dsimp only [s]; positivity
  have hactive (z : BitString m) (hz : z ∈ T) (hb : C o+(k : ℝ) < C z) :
      z e = true ∧ s ≤ (H : ℝ)-1 ∧ C z-C o = (H : ℝ)-1 := by
    have he : z e = true := by
      cases he : z e
      · have hc : C z = C o := by rw [htreecost z hz,he,hco]; simp
        have hk : (0 : ℝ) ≤ k := by positivity
        linarith only [hc,hb,hk]
      · rfl
    have hc : C z-C o = (H : ℝ)-1 := by rw [htreecost z hz,he,hco]; simp
    have hkg : (k : ℝ) < C z-C o := by linarith only [hb]
    have hg := integer_edgeCost_gap_ge_succ W z o k hkg
    change s ≤ C z-C o at hg
    exact ⟨he,hg.trans_eq hc,hc⟩
  have hB (z : BitString m) : 0 ≤ B z := by
    dsimp only [B]
    split_ifs with hg
    · exact le_rfl
    · have hlog := Real.log_nonneg ((le_div_iff₀ hs).mpr
        (by simpa only [one_mul] using not_lt.mp hg))
      linarith only [hlog]
  have hsupport (z : BitString m) (hz : z ∈ S) (y : BitString m) (hpz : P z y ≠ 0) : y ∈ S := by
    by_contra hn
    exact hpz (edgeSubset_transition_non_connected ends w hwR penalty hpenalty law z y hz hn)
  have hcharge (N : ℕ) (z : BitString m) (_hz : z ∈ S) (ht : z ∈ T) (hn : z ∉ A) :
      q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z ≤ B z := by
    have hb : C o+(k : ℝ) < C z := lt_of_not_ge (fun h => hn ⟨ht,h⟩)
    obtain ⟨he,hsH,hc⟩ := hactive z ht hb
    have h := hcharges s hs hsH z ht he N
    change q+expectedValueAfter P (finiteTreeBoundaryBudget P T q B N) z ≤
      1+Real.log (((H : ℝ)-1)/s) at h
    simpa only [B,hc,if_neg (not_lt.mpr hsH)] using h
  have hrun := finiteTreeBoundaryBudget_runtime_bound P (law.transition_stochastic _) T S A
    q hq B (fun z hz => hz.1) (fun z _hz _ht => hB z) hsupport hcharge x hx.connected hx
  obtain ⟨hraw,hphysical⟩ := edgeSubset_query_runtime_le_selected ends w penalty law A x
  change runtimeSup J {a | a.2 ∈ A} (x,x) ≤ runtimeSup P A x at hraw
  change (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ A} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
        runtimeSup P A x+1 at hphysical
  change runtimeSup P A x ≤ ENNReal.ofReal R ∧
    runtimeSup J {a | a.2 ∈ A} (x,x) ≤ ENNReal.ofReal R ∧
    (∫⁻ path : ℕ → (BitString m × BitString m),
      transitionTrajectoryFirstHittingTime {a | a.2 ∈ A} (x,x) path + 1
      ∂transitionTrajectoryMeasure J (edgeSubset_queryTransition_stochastic ends w penalty law) (x,x)) ≤
      if C x ≤ C o+k then 1 else ENNReal.ofReal R
  by_cases hg : C x ≤ C o+k
  · have hlow : C x-C o < s := by dsimp only [s]; linarith only [hg]
    have hb : B x = 0 := if_pos hlow
    rw [hb] at hrun
    have hz : runtimeSup P A x = 0 := le_antisymm (by simpa using hrun) bot_le
    rw [hz] at hraw hphysical
    have hr : R = 0 := if_pos hg
    rw [hr,if_pos hg]
    exact ⟨by simpa using hz.le,by simpa using hraw,by simpa using hphysical⟩
  · obtain ⟨_he,hsH,hc⟩ := hactive x hx (lt_of_not_ge hg)
    let Bactual := 1+Real.log (((H : ℝ)-1)/s)
    have hb : B x = Bactual := by simp only [B,hc,if_neg (not_lt.mpr hsH)]; rfl
    rw [hb] at hrun
    have hbn : 0 ≤ Bactual/q := div_nonneg (by simpa only [hb] using hB x) hq.le
    have hmargin : Bactual/q+1 ≤ Rsource :=
      oneHeavy_source_startup_margin (ν : ℝ) (H : ℝ) s q hν hHR hs hq hqone
    have hsource : runtimeSup P A x ≤ ENNReal.ofReal Rsource :=
      hrun.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmargin]))
    have hr : R = Rsource := if_neg hg
    rw [hr,if_neg hg]
    refine ⟨hsource,hraw.trans hsource,?_⟩
    have hadd : ENNReal.ofReal (Bactual/q)+1 = ENNReal.ofReal (Bactual/q+1) := by
      rw [ENNReal.ofReal_add hbn (by norm_num)]
      norm_num
    have hstep : runtimeSup P A x+1 ≤ ENNReal.ofReal (Bactual/q)+1 :=
      add_le_add hrun (le_refl (1 : ENNReal))
    exact hphysical.trans (hstep.trans (hadd.le.trans (ENNReal.ofReal_le_ofReal hmargin)))




/-- A connected raw child needs at most as many added coordinates in a
spanning tree as the number of base flips. Every other addition is removable
while preserving connectedness. This is the graph deletion-degree bound for
fixed-deletion mutation channels;no stochastic or progress premise is used. -/
theorem edgeSubset_connected_removable_added_card
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (D A : MutationMask m) (hA : ∀ i ∈ A, x i = false)
    (hy : (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected) :
    A.card ≤ D.card+
      (A.filter (fun i =>
        (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase i))).Connected)).card := by
  classical
  let E : Fin m → Sym2 V := fun i => s((ends i).1,(ends i).2)
  let y := mutateWithMask x (D ∪ A)
  obtain ⟨T,hTx,hT⟩ := hx.exists_isTree_le
  let K := D.image E
  let H := T.deleteEdges (K : Set (Sym2 V))
  have hHT : H ≤ T := T.deleteEdges_le _
  have hHY : H ≤ edgeSubsetGraph ends y := by
    intro u v huv
    obtain ⟨huvT,hnot⟩ := SimpleGraph.deleteEdges_adj.mp huv
    have huvx : s(u,v) ∈ (edgeSubsetGraph ends x).edgeSet := hTx huvT
    obtain ⟨i,hxi,hei⟩ := (edgeSubset_edge_mem_iff ends hnoloop x s(u,v)).mp huvx
    have hiD : i ∉ D := by
      intro hi
      apply hnot
      exact Finset.mem_image.mpr ⟨i,hi,hei⟩
    have hiA : i ∉ A := by
      intro hi
      have hh := hA i hi
      rw [hxi] at hh
      contradiction
    have hyi : y i = true := by simp [y,mutateWithMask,hiD,hiA,hxi]
    exact (edgeSubset_edge_mem_iff ends hnoloop y s(u,v)).mpr ⟨i,hyi,hei⟩
  obtain ⟨R,hHR,hRY,hR⟩ := hy.exists_isTree_le_of_le_of_isAcyclic hHY (hT.isAcyclic.anti hHT)
  have hHE : H.edgeFinset = T.edgeFinset \ K := SimpleGraph.edgeFinset_deleteEdges (G := T) K
  have hcover : T.edgeFinset ⊆ H.edgeFinset ∪ K := by
    intro e he
    by_cases hk : e ∈ K
    · exact Finset.mem_union.mpr (Or.inr hk)
    · apply Finset.mem_union.mpr
      left
      rw [hHE]
      exact Finset.mem_sdiff.mpr ⟨he,hk⟩
  have hKcard : K.card ≤ D.card := Finset.card_image_le
  have hTcard : T.edgeFinset.card ≤ H.edgeFinset.card+D.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hKcard _))
  have hHRf : H.edgeFinset ⊆ R.edgeFinset := SimpleGraph.edgeFinset_mono hHR
  have hnew : (R.edgeFinset \ H.edgeFinset).card ≤ D.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hHRf
    have hr := hR.card_edgeFinset
    have ht := hT.card_edgeFinset
    omega
  let B := A.filter (fun i => E i ∈ R.edgeFinset)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hnotx (i : Fin m) (hi : i ∈ A) : E i ∉ (edgeSubsetGraph ends x).edgeSet := by
    intro he
    obtain ⟨j,hxj,hje⟩ := (edgeSubset_edge_mem_iff ends hnoloop x (E i)).mp he
    have hji : j = i := hends hje
    subst j
    rw [hA i hi] at hxj
    contradiction
  have hBimage : B.image E ⊆ R.edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hiA,hiR⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hiR,?_⟩
    intro hiH
    apply hnotx i hiA
    exact SimpleGraph.edgeSet_mono (hHT.trans hTx) (SimpleGraph.mem_edgeFinset.mp hiH)
  have hBcard : B.card ≤ D.card := by
    calc
      B.card = (B.image E).card := (Finset.card_image_of_injective B hends).symm
      _ ≤ (R.edgeFinset \ H.edgeFinset).card := Finset.card_le_card hBimage
      _ ≤ D.card := hnew
  have hrem : A \ B ⊆ A.filter (fun i =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase i))).Connected) := by
    intro i hi
    obtain ⟨hiA,hiB⟩ := Finset.mem_sdiff.mp hi
    have hiR : E i ∉ R.edgeFinset := fun hh => hiB (Finset.mem_filter.mpr ⟨hiA,hh⟩)
    have hRnext : R ≤ edgeSubsetGraph ends (mutateWithMask x (D ∪ A.erase i)) := by
      intro u v huv
      have huvy : s(u,v) ∈ (edgeSubsetGraph ends y).edgeSet := hRY huv
      obtain ⟨k,hyk,hek⟩ := (edgeSubset_edge_mem_iff ends hnoloop y s(u,v)).mp huvy
      have hki : k ≠ i := by
        intro hh
        subst k
        apply hiR
        apply SimpleGraph.mem_edgeFinset.mpr
        change s((ends i).1,(ends i).2) ∈ R.edgeSet
        rw [hek]
        exact huv
      have hsame : mutateWithMask x (D ∪ A.erase i) k = y k := by
        simp [y,mutateWithMask,hki]
      exact (edgeSubset_edge_mem_iff ends hnoloop _ s(u,v)).mpr ⟨k,by rw [hsame]; exact hyk,hek⟩
    exact Finset.mem_filter.mpr ⟨hiA,hR.connected.mono hRnext⟩
  have hc := Finset.card_sdiff_add_card_eq_card hBA
  have hm := Finset.card_le_card hrem
  omega



/-- Finite-family deletion balance;the public graph theorem below constructs
its degree hypothesis from actual connected children and the heavy cap. -/
private theorem cappedFamily_added_moment_le
    {m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D K : MutationMask m) (hDK : Disjoint D K)
    (S : Finset (MutationMask m)) (hSK : ∀ A ∈ S, A ⊆ K)
    (hdeg : ∀ A ∈ S,
      A.card ≤ D.card+(A.filter (fun i => A.erase i ∈ S)).card) :
    (∑ A ∈ S, mutationMaskWeight p (D ∪ A)*(A.card : ℝ)) ≤
      ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*
        ∑ A ∈ S, mutationMaskWeight p (D ∪ A) := by
  classical
  let μ := fun A : MutationMask m => mutationMaskWeight p (D ∪ A)
  let r := fun A : MutationMask m => A.filter (fun i => A.erase i ∈ S)
  let T := S.sigma r
  let U := S.sigma (fun A => K \ A)
  let f : (Σ _ : MutationMask m, Fin m) → (Σ _ : MutationMask m, Fin m) :=
    fun t => ⟨t.1.erase t.2,t.2⟩
  let Z := ∑ A ∈ S, μ A
  let M := ∑ A ∈ S, μ A*(A.card : ℝ)
  let E := ∑ A ∈ S, μ A*((r A).card : ℝ)
  have hμ (A : MutationMask m) : 0 ≤ μ A := mutationMaskWeight_nonneg hp0 hp1 _
  have hmap : T.image f ⊆ U := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨haS,haR⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hai,hae⟩ := Finset.mem_filter.mp haR
    exact Finset.mem_sigma.mpr ⟨hae,Finset.mem_sdiff.mpr
      ⟨hSK a.1 haS hai,Finset.notMem_erase _ _⟩⟩
  have hinj : Set.InjOn f (↑T : Set (Σ _ : MutationMask m, Fin m)) := by
    intro a ha b hb hab
    have hi := congrArg (fun t : Σ _ : MutationMask m, Fin m => t.2) hab
    change a.2 = b.2 at hi
    have hs : a.1.erase a.2 = b.1.erase b.2 := congrArg Sigma.fst hab
    have hai := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
    have hbi := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).1
    have hA : a.1 = b.1 := by
      calc
        a.1 = insert a.2 (a.1.erase a.2) := (Finset.insert_erase hai).symm
        _ = insert b.2 (b.1.erase b.2) := by rw [hs,hi]
        _ = b.1 := Finset.insert_erase hbi
    exact Sigma.ext hA (heq_of_eq hi)
  have hbalance (t : Σ _ : MutationMask m, Fin m) (ht : t ∈ T) :
      (1-p)*μ t.1 = p*μ (f t).1 := by
    obtain ⟨hAS,hiR⟩ := Finset.mem_sigma.mp ht
    have hiA := (Finset.mem_filter.mp hiR).1
    have hiD : t.2 ∉ D := fun hh =>
      Finset.disjoint_left.mp hDK hh (hSK t.1 hAS hiA)
    have herase : (D ∪ t.1).erase t.2 = D ∪ t.1.erase t.2 := by
      ext j
      by_cases hj : j = t.2 <;> simp [hj,hiD]
    have h := mutationMaskWeight_erase_balance p (D ∪ t.1) t.2
      (Finset.mem_union.mpr (Or.inr hiA))
    rw [herase] at h
    exact h
  have hsumL : (∑ t ∈ T, (1-p)*μ t.1) = (1-p)*E := by
    change (∑ t ∈ S.sigma r, (1-p)*μ t.1) = _
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const,nsmul_eq_mul]
    dsimp only [E]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hAS
    ring
  have hsumR : (∑ t ∈ U, p*μ t.1) = p*((K.card : ℝ)*Z-M) := by
    change (∑ t ∈ S.sigma (fun A => K \ A), p*μ t.1) = _
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const,nsmul_eq_mul]
    calc
      (∑ A ∈ S, ((K \ A).card : ℝ)*(p*μ A)) =
          ∑ A ∈ S, p*((K.card : ℝ)*μ A-μ A*(A.card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro A hAS
        have hn := Finset.card_sdiff_add_card_eq_card (hSK A hAS)
        have hc : ((K \ A).card : ℝ)+(A.card : ℝ) = (K.card : ℝ) := by exact_mod_cast hn
        have he : ((K \ A).card : ℝ) = (K.card : ℝ)-(A.card : ℝ) := by
          linarith only [hc]
        rw [he]
        ring
      _ = p*((K.card : ℝ)*Z-M) := by
        dsimp only [Z,M]
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hflow : (1-p)*E ≤ p*((K.card : ℝ)*Z-M) := by
    rw [← hsumL,← hsumR]
    calc
      (∑ t ∈ T, (1-p)*μ t.1) = ∑ t ∈ T, p*μ (f t).1 :=
        Finset.sum_congr rfl hbalance
      _ = ∑ t ∈ T.image f, p*μ t.1 := by rw [Finset.sum_image hinj]
      _ ≤ ∑ t ∈ U, p*μ t.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap (fun t _ht _hn => mul_nonneg hp0 (hμ t.1))
  have hlower : M ≤ (D.card : ℝ)*Z+E := by
    calc
      M ≤ ∑ A ∈ S, μ A*((D.card : ℝ)+((r A).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro A hAS
        have hd : (A.card : ℝ) ≤ (D.card : ℝ)+((r A).card : ℝ) := by
          exact_mod_cast hdeg A hAS
        exact mul_le_mul_of_nonneg_left hd (hμ A)
      _ = (D.card : ℝ)*Z+E := by
        dsimp only [Z,E]
        simp only [mul_add,Finset.sum_add_distrib]
        rw [← Finset.sum_mul]
        ring
  have hscaled := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hp1)
  change M ≤ ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*Z
  nlinarith only [hscaled,hflow]

/-- The actual connected heavy-capped addition family satisfies the Bernoulli
addition-count moment bound. Feasible erasures are derived from spanning
trees;no degree,drift,selection or return estimate is assumed. -/
theorem edgeSubset_connected_capped_added_moment_le
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (D K H : MutationMask m) (hDK : Disjoint D K)
    (hK : ∀ i ∈ K, x i = false) (b : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let S := K.powerset.filter (fun A =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
        (A ∩ H).card ≤ b)
    (∑ A ∈ S, mutationMaskWeight p (D ∪ A)*(A.card : ℝ)) ≤
      ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*
        ∑ A ∈ S, mutationMaskWeight p (D ∪ A) := by
  classical
  let S := K.powerset.filter (fun A =>
    (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
      (A ∩ H).card ≤ b)
  have hSK : ∀ A ∈ S, A ⊆ K := by
    intro A hAS
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hAS).1
  apply cappedFamily_added_moment_le p hp0 hp1 D K hDK S hSK
  intro A hAS
  obtain ⟨_hAK,hconn,hcap⟩ := Finset.mem_filter.mp hAS
  have hA : ∀ i ∈ A, x i = false := fun i hi => hK i (hSK A hAS hi)
  have hd := edgeSubset_connected_removable_added_card ends hends hnoloop x hx D A hA hconn
  apply hd.trans
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiA,hci⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨hiA,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset _ _).trans (hSK A hAS)),hci,?_⟩⟩
  have hsub : A.erase i ∩ H ⊆ A ∩ H :=
    Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _)
  exact (Finset.card_le_card hsub).trans hcap

/-- Shared analysis potential for two-level cleanup:heavy count plus surplus
edge count on cyclic states,and zero on literal TREE states.No algorithm
or mutation distribution is changed by this analysis definition. -/
noncomputable def edgeSubset_twoLevelCleanupPotential
    {V : Type*} {m : ℕ} (ends : Fin m → V × V)
    (H : MutationMask m) (z : BitString m) : ℝ :=
  if (edgeSubsetGraph ends z).IsTree then 0 else
    (((H.filter (fun i => z i = true)).card+
      (oneCount z-(Nat.card V-1)) : ℕ) : ℝ)

/-- Selected deletions and absent additions give exact count balance on
every coordinate block,without a graph or selection assumption. -/
private theorem selected_absent_block_count_balance
    {m : ℕ} (x : BitString m) (D A B : MutationMask m)
    (hD : ∀ i ∈ D, x i = true) (hA : ∀ i ∈ A, x i = false) :
    (B.filter (fun i => mutateWithMask x (D ∪ A) i = true)).card+(B ∩ D).card =
      (B.filter (fun i => x i = true)).card+(B ∩ A).card := by
  classical
  have hbit (i : Fin m) :
      bitValue (mutateWithMask x (D ∪ A) i)+(if i ∈ D then 1 else 0) =
        bitValue (x i)+(if i ∈ A then 1 else 0) := by
    by_cases hiD : i ∈ D
    · have hxi := hD i hiD
      have hiA : i ∉ A := by intro hi; have hh := hA i hi; rw [hxi] at hh; contradiction
      simp [mutateWithMask,hiD,hiA,hxi,bitValue]
    · by_cases hiA : i ∈ A
      · simp [mutateWithMask,hiD,hiA,hA i hiA,bitValue]
      · simp [mutateWithMask,hiD,hiA]
  have hc (z : BitString m) :
      (B.filter (fun i => z i = true)).card = ∑ i ∈ B, bitValue (z i) := by
    simp only [Finset.card_filter,bitValue]
  have hd : (B ∩ D).card = ∑ i ∈ B, if i ∈ D then 1 else 0 := by
    have hs : B.filter (fun i => i ∈ D) = B ∩ D := by ext i; simp
    rw [← hs,Finset.card_filter]
  have ha : (B ∩ A).card = ∑ i ∈ B, if i ∈ A then 1 else 0 := by
    have hs : B.filter (fun i => i ∈ A) = B ∩ A := by ext i; simp
    rw [← hs,Finset.card_filter]
  have hs := Finset.sum_congr (s₁ := B) rfl (fun i _hi => hbit i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← hc,← hc,← hd,← ha] at hs
  exact hs

/-- Two-level graph cost separates total selected coordinates and heavy
selected coordinates;this is an identity of the original scalar objective. -/
private theorem twoLevel_cost_formula
    {m : ℕ} (H : MutationMask m) (W : ℝ) (z : BitString m) :
    (∑ i, if z i then (if i ∈ H then W else 1) else 0) =
      (oneCount z : ℝ)+(W-1)*((H.filter (fun i => z i = true)).card : ℝ) := by
  classical
  have ht (i : Fin m) :
      (if z i then (if i ∈ H then W else 1) else 0) =
        (bitValue (z i) : ℝ)+(W-1)*(if i ∈ H ∧ z i = true then 1 else 0) := by
    by_cases hi : i ∈ H <;> cases hz : z i <;> simp [hi,bitValue]
  have hh : (∑ i : Fin m, if i ∈ H ∧ z i = true then (1 : ℝ) else 0) =
      ((H.filter (fun i => z i = true)).card : ℝ) := by
    rw [Finset.sum_boole]
    have hs : Finset.univ.filter (fun i : Fin m => i ∈ H ∧ z i = true) =
        H.filter (fun i => z i = true) := by ext i; simp
    exact congrArg (fun B : MutationMask m => (B.card : ℝ)) hs
  simp_rw [ht]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hh]
  rw [oneCount,Nat.cast_sum]

/-- Every actual standard-rate connected net-heavy-decrease channel has
nonnegative cleanup-potential gain.Dominant weights prove raw-child
acceptance;graph counts and capped mutation moments prove the gain. -/
theorem edgeSubset_twoLevel_heavy_decrease_channel_nonneg
    {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (D K : MutationMask m) (hD : ∀ i ∈ D, x i = true)
    (hK : ∀ i ∈ K, x i = false) (hb : 0 < (D ∩ H).card) :
    let p : ℝ := 1/(m : ℝ)
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    let S := K.powerset.filter (fun A =>
      (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
        (A ∩ H).card ≤ (D ∩ H).card-1)
    0 ≤ ∑ A ∈ S, mutationMaskWeight p (D ∪ A)*
      (edgeSubset_twoLevelCleanupPotential ends H x-
        edgeSubset_twoLevelCleanupPotential ends H
          (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A))) := by
  classical
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let S := K.powerset.filter (fun A =>
    (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
      (A ∩ H).card ≤ (D ∩ H).card-1)
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let ν := Nat.card V-1
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
  let μ := fun A : MutationMask m => mutationMaskWeight p (D ∪ A)
  let Z := ∑ A ∈ S, μ A
  let M := ∑ A ∈ S, μ A*(A.card : ℝ)
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 ≤ p := (one_div_pos.mpr hmp).le
  have hp1 : p ≤ 1 := (div_le_one hmp).mpr hmone
  have hWone : 1 < W := lt_of_le_of_lt hmone hW
  have hDK : Disjoint D K := by
    apply Finset.disjoint_left.mpr
    intro i hiD hiK
    have hh := hK i hiK
    rw [hD i hiD] at hh
    contradiction
  have hSK : ∀ A ∈ S, A ⊆ K := by
    intro A hAS
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hAS).1
  have hcount (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : ν ≤ oneCount z := by
    have hc := hz.card_vert_le_card_edgeSet_add_one
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc
    dsimp only [ν]
    omega
  have htreecount (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) : oneCount z = ν := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hz).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at hc
    dsimp only [ν]
    omega
  have hFexpr (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected)
      (ht : ¬ (edgeSubsetGraph ends z).IsTree) :
      F z = (c z : ℝ)+(oneCount z : ℝ)-(ν : ℝ) := by
    dsimp only [F,edgeSubset_twoLevelCleanupPotential]
    rw [if_neg ht,Nat.cast_add,Nat.cast_sub (hcount z hz)]
    dsimp only [c,ν]
    ring
  have hFupper (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      F z ≤ (c z : ℝ)+(oneCount z : ℝ)-(ν : ℝ) := by
    by_cases ht : (edgeSubsetGraph ends z).IsTree
    · have hzero : F z = 0 := by
        dsimp only [F,edgeSubset_twoLevelCleanupPotential]
        rw [if_pos ht]
      rw [hzero,htreecount z ht]
      have hc : 0 ≤ (c z : ℝ) := Nat.cast_nonneg _
      linarith only [hc]
    · exact (hFexpr z hz ht).le
  have hFx : F x = (c x : ℝ)+(oneCount x : ℝ)-(ν : ℝ) :=
    hFexpr x hx (fun hh => hcycle hh.isAcyclic)
  have hxone : (1 : ℝ) ≤ oneCount x := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hb
    have hiD := (Finset.mem_inter.mp hi).1
    have hh : 1 ≤ (Finset.univ.filter (fun j => x j = true)).card :=
      Finset.one_le_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD i hiD⟩⟩
    have hn : 1 ≤ oneCount x := by simpa only [Finset.card_filter,oneCount,bitValue] using hh
    exact_mod_cast hn
  have hformula (z : BitString m) : C z = (oneCount z : ℝ)+(W-1)*(c z : ℝ) :=
    twoLevel_cost_formula H W z
  have hcomponents (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have hpoint (A : MutationMask m) (hAS : A ∈ S) :
      (D.card : ℝ)+1-(A.card : ℝ) ≤
        F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A)) := by
    obtain ⟨_hAK,hy,hcap⟩ := Finset.mem_filter.mp hAS
    have hA : ∀ i ∈ A, x i = false := fun i hi => hK i (hSK A hAS hi)
    let y := mutateWithMask x (D ∪ A)
    have hbal := selected_absent_block_count_balance x D A H hD hA
    rw [Finset.inter_comm H D,Finset.inter_comm H A] at hbal
    change c y+(D ∩ H).card = c x+(A ∩ H).card at hbal
    have hdec : c y+1 ≤ c x := by omega
    have hdecR : (c y : ℝ)+1 ≤ c x := by exact_mod_cast hdec
    have htotal := selected_absent_block_count_balance x D A Finset.univ hD hA
    have htotalN : oneCount y+D.card = oneCount x+A.card := by
      simpa only [Finset.univ_inter,Finset.card_filter,oneCount,bitValue] using htotal
    have htotalR : (oneCount y : ℝ)+(D.card : ℝ) = (oneCount x : ℝ)+(A.card : ℝ) := by
      exact_mod_cast htotalN
    have hybound : (oneCount y : ℝ) ≤ m := by exact_mod_cast oneCount_le y
    have hcost : C y < C x := by
      rw [hformula,hformula]
      have hmul := mul_le_mul_of_nonneg_left hdecR (sub_nonneg.mpr hWone.le)
      nlinarith only [hmul,hxone,hybound,hW]
    have ha : Accepts (edgeSubsetFitness ends w penalty) x y := by
      dsimp only [Accepts,edgeSubsetFitness]
      rw [hcomponents x hx,hcomponents y hy]
      simp only [Nat.cast_one,mul_one]
      change -(penalty+C x) ≤ -(penalty+C y)
      linarith only [hcost]
    have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A) = y :=
      elitistSelect_of_accepts _ x y ha
    rw [hsel]
    have hupper := hFupper y hy
    linarith only [hupper,hFx,htotalR,hdecR]
  have hmoment := edgeSubset_connected_capped_added_moment_le ends hends hnoloop x hx
    D K H hDK hK ((D ∩ H).card-1) p hp0 hp1
  change M ≤ ((1-p)*(D.card : ℝ)+p*(K.card : ℝ))*Z at hmoment
  have hμ (A : MutationMask m) : 0 ≤ μ A := mutationMaskWeight_nonneg hp0 hp1 _
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun A _hAS => hμ A)
  have hpK : p*(K.card : ℝ) ≤ 1 := by
    have hn : K.card ≤ m := by simpa only [Fintype.card_fin] using (Finset.card_le_univ K)
    have hc : (K.card : ℝ) ≤ m := by exact_mod_cast hn
    calc
      p*(K.card : ℝ) = (K.card : ℝ)/(m : ℝ) := by dsimp only [p]; ring
      _ ≤ 1 := (div_le_one hmp).mpr hc
  have hcoeff : 0 ≤ 1+p*(D.card : ℝ)-p*(K.card : ℝ) := by
    have hd := mul_nonneg hp0 (Nat.cast_nonneg D.card : (0 : ℝ) ≤ D.card)
    linarith only [hd,hpK]
  have hweighted := Finset.sum_le_sum (s := S) (fun A hAS =>
    mul_le_mul_of_nonneg_left (hpoint A hAS) (hμ A))
  have heq : (∑ A ∈ S, μ A*((D.card : ℝ)+1-(A.card : ℝ))) =
      ((D.card : ℝ)+1)*Z-M := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    dsimp only [Z,M]
    ring
  rw [heq] at hweighted
  have hnonneg := mul_nonneg hcoeff hZ
  change 0 ≤ ∑ A ∈ S, μ A*(F x-F
    (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A)))
  nlinarith only [hweighted,hmoment,hnonneg]

/-- TREE reset can only increase cleanup gain from a connected cyclic parent;
the unreset change is the exact heavy-count plus edge-count difference. -/
private theorem twoLevel_cleanup_gain_ge_counts
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (x y : BitString m)
    (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (hy : (edgeSubsetGraph ends y).Connected) :
    (((H.filter (fun i => x i = true)).card : ℝ)-
      ((H.filter (fun i => y i = true)).card : ℝ))+
        (oneCount x : ℝ)-(oneCount y : ℝ) ≤
      edgeSubset_twoLevelCleanupPotential ends H x-
        edgeSubset_twoLevelCleanupPotential ends H y := by
  classical
  let ν := Nat.card V-1
  let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
  let F := edgeSubset_twoLevelCleanupPotential ends H
  have hc (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) : ν ≤ oneCount z := by
    have h := hz.card_vert_le_card_edgeSet_add_one
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at h
    dsimp only [ν]
    omega
  have hexpr (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected)
      (ht : ¬ (edgeSubsetGraph ends z).IsTree) :
      F z = (c z : ℝ)+(oneCount z : ℝ)-(ν : ℝ) := by
    dsimp only [F,edgeSubset_twoLevelCleanupPotential]
    rw [if_neg ht,Nat.cast_add,Nat.cast_sub (hc z hz)]
    dsimp only [c,ν]
    ring
  have hfx := hexpr x hx (fun h => hcycle h.isAcyclic)
  have hfy : F y ≤ (c y : ℝ)+(oneCount y : ℝ)-(ν : ℝ) := by
    by_cases ht : (edgeSubsetGraph ends y).IsTree
    · have h := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at h
      have hyc : oneCount y = ν := by dsimp only [ν]; omega
      have hzero : F y = 0 := by
        dsimp only [F,edgeSubset_twoLevelCleanupPotential]
        rw [if_pos ht]
      rw [hzero,hyc]
      have hnon : 0 ≤ (c y : ℝ) := Nat.cast_nonneg _
      linarith only [hnon]
    · exact (hexpr y hy ht).le
  change (c x : ℝ)-(c y : ℝ)+(oneCount x : ℝ)-(oneCount y : ℝ) ≤ F x-F y
  linarith only [hfx,hfy]

/-- Reindex the already certified mixed subset moments on one forced flip,
a free addition block,and its forbidden complement.No independence is assumed. -/
private theorem singleton_addition_family_moment
    {m : ℕ} (p : ℝ) (e : Fin m) (K : MutationMask m) (he : e ∉ K) :
    (∑ A ∈ K.powerset, mutationMaskWeight p (insert e A)*(A.card : ℝ)) =
      p*(K.card : ℝ)*(∑ A ∈ K.powerset, mutationMaskWeight p (insert e A)) := by
  classical
  let R : MutationMask m := {e}
  let T := (insert e K)ᶜ
  have hKR : Disjoint K R := by simpa only [R,Finset.disjoint_singleton_right] using he
  have hKT : Disjoint K T := by
    apply Finset.disjoint_left.mpr
    intro i hiK hiT
    exact (Finset.mem_compl.mp hiT) (Finset.mem_insert_of_mem hiK)
  have hRT : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro i hiR hiT
    have hi : i = e := Finset.mem_singleton.mp hiR
    subst i
    exact (Finset.mem_compl.mp hiT) (Finset.mem_insert_self _ _)
  have hreindex (r : ℕ) :
      (∑ A ∈ K.powerset, mutationMaskWeight p (insert e A)*(Nat.choose A.card r : ℝ)) =
        ∑ M : MutationMask m, if R ⊆ M ∧ Disjoint T M then
          mutationMaskWeight p M*(Nat.choose (K ∩ M).card r : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun A _ => insert e A) ?_ ?_ ?_ ?_
    · intro A hA
      have hAK := Finset.mem_powerset.mp hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · apply Finset.disjoint_left.mpr
        intro i hiT hiM
        apply Finset.mem_compl.mp hiT
        rcases Finset.mem_insert.mp hiM with hi | hi
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · exact Finset.mem_insert_of_mem (hAK hi)
    · intro A hA B hB hab
      have heA : e ∉ A := fun h => he (Finset.mem_powerset.mp hA h)
      have heB : e ∉ B := fun h => he (Finset.mem_powerset.mp hB h)
      have h := congrArg (fun M : MutationMask m => M.erase e) hab
      simpa only [Finset.erase_insert heA,Finset.erase_insert heB] using h
    · intro M hM
      obtain ⟨_hu,hRM,hTM⟩ := Finset.mem_filter.mp hM
      have heM : e ∈ M := hRM (Finset.mem_singleton_self _)
      have hMK : M ⊆ insert e K := by
        intro i hi
        by_contra hn
        exact Finset.disjoint_left.mp hTM (Finset.mem_compl.mpr hn) hi
      have hAK : M.erase e ⊆ K := by
        intro i hi
        obtain ⟨hie,hiM⟩ := Finset.mem_erase.mp hi
        rcases Finset.mem_insert.mp (hMK hiM) with h | h
        · exact False.elim (hie h)
        · exact h
      exact ⟨M.erase e,Finset.mem_powerset.mpr hAK,Finset.insert_erase heM⟩
    · intro A hA
      have hAK := Finset.mem_powerset.mp hA
      have hcap : K ∩ insert e A = A := by
        ext i
        simp only [Finset.mem_inter,Finset.mem_insert]
        constructor
        · rintro ⟨hiK,hi | hi⟩
          · subst i; exact False.elim (he hiK)
          · exact hi
        · intro hi
          exact ⟨hAK hi,Or.inr hi⟩
      rw [hcap]
  have h0 := (hreindex 0).trans (independentBitMask_mixedSubsetMoment p K R T hKR hKT hRT 0)
  have h1 := (hreindex 1).trans (independentBitMask_mixedSubsetMoment p K R T hKR hKT hRT 1)
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.choose_one_right,
    R,Finset.card_singleton,pow_one,pow_zero] at h0 h1
  rw [h0]
  rw [h1]
  ring

/-- Raw connectivity and elitist acceptance for a removable selected coordinate
with cheap additions;the cheap-coordinate case permits only its singleton. -/
private theorem twoLevel_nonbridge_selected_gain
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (e : Fin m) (hxe : x e = true)
    (hwithout : (edgeSubsetGraph ends (mutateWithMask x {e})).Connected)
    (A : MutationMask m) (hA : ∀ i ∈ A, x i = false)
    (hcheap : ∀ i ∈ A, i ∉ H) (hcase : e ∈ H ∨ A = ∅) :
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    1+(if e ∈ H then 1 else 0 : ℝ)-(A.card : ℝ) ≤
      edgeSubset_twoLevelCleanupPotential ends H x-
        edgeSubset_twoLevelCleanupPotential ends H
          (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)) := by
  classical
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let y := mutateWithMask x (insert e A)
  let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  change 1+(if e ∈ H then 1 else 0 : ℝ)-(A.card : ℝ) ≤
    edgeSubset_twoLevelCleanupPotential ends H x-
      edgeSubset_twoLevelCleanupPotential ends H
        (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A))
  have heA : e ∉ A := by intro h; have hh := hA e h; rw [hxe] at hh; contradiction
  have hy : (edgeSubsetGraph ends y).Connected := by
    apply hwithout.mono
    intro u v huv
    obtain ⟨k,hk,hkuv⟩ := (edgeSubset_edge_mem_iff ends hnoloop _ s(u,v)).mp huv
    have hke : k ≠ e := by
      intro heq
      subst k
      simp only [mutateWithMask_single_same,hxe,flipBit_true] at hk
      contradiction
    have hxk : x k = true := by simpa only [mutateWithMask_single_other x e k hke] using hk
    have hkA : k ∉ A := by intro h; have hh := hA k h; rw [hxk] at hh; contradiction
    exact (edgeSubset_edge_mem_iff ends hnoloop y s(u,v)).mpr
      ⟨k,by simp [y,mutateWithMask,hke,hkA,hxk],hkuv⟩
  have hD : ∀ i ∈ ({e} : MutationMask m), x i = true := by
    intro i hi
    have hiE : i = e := Finset.mem_singleton.mp hi
    simpa only [hiE] using hxe
  have hAH : H ∩ A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hcheap i (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi).1
  have hbal := selected_absent_block_count_balance x {e} A H hD hA
  have hcard : (H ∩ ({e} : MutationMask m)).card = if e ∈ H then 1 else 0 := by
    by_cases he : e ∈ H
    · rw [Finset.inter_singleton_of_mem he,Finset.card_singleton,if_pos he]
    · rw [Finset.inter_singleton_of_notMem he,Finset.card_empty,if_neg he]
  rw [hAH,Finset.card_empty,hcard,Finset.singleton_union,Nat.add_zero] at hbal
  change c y+(if e ∈ H then 1 else 0) = c x at hbal
  have htotal := selected_absent_block_count_balance x {e} A Finset.univ hD hA
  have htotalN : oneCount y+1 = oneCount x+A.card := by
    simpa only [Finset.univ_inter,Finset.card_singleton,Finset.singleton_union,
      Finset.card_filter,oneCount,bitValue] using htotal
  have htotalR : (oneCount y : ℝ)+1 = (oneCount x : ℝ)+(A.card : ℝ) := by exact_mod_cast htotalN
  have hheavyR : (c y : ℝ)+(if e ∈ H then 1 else 0 : ℝ) = c x := by exact_mod_cast hbal
  have hmul := congrArg (fun t : ℝ => (W-1)*t) hheavyR
  have hformula (z : BitString m) : C z = (oneCount z : ℝ)+(W-1)*(c z : ℝ) :=
    twoLevel_cost_formula H W z
  have hcost : C y < C x := by
    rw [hformula,hformula]
    rcases hcase with he | hEmpty
    · rw [if_pos he] at hmul
      have hn : A.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
      have hAr : (A.card : ℝ) ≤ m := by exact_mod_cast hn
      nlinarith only [hmul,htotalR,hAr,hW]
    · have ha0 : (A.card : ℝ) = 0 := by rw [hEmpty,Finset.card_empty]; norm_num
      by_cases he : e ∈ H
      · rw [if_pos he] at hmul
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith only [hmul,htotalR,ha0,hm,hW]
      · rw [if_neg he] at hmul
        nlinarith only [hmul,htotalR,ha0]
  have hcomp (z : BitString m) (hz : (edgeSubsetGraph ends z).Connected) :
      Nat.card (edgeSubsetGraph ends z).ConnectedComponent = 1 := by
    letI := hz.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨hz.preconnected.subsingleton_connectedComponent,inferInstance⟩
  have ha : Accepts (edgeSubsetFitness ends w penalty) x y := by
    dsimp only [Accepts,edgeSubsetFitness]
    rw [hcomp x hx,hcomp y hy]
    simp only [Nat.cast_one,mul_one]
    change -(penalty+C x) ≤ -(penalty+C y)
    linarith only [hcost]
  have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A) = y :=
    elitistSelect_of_accepts _ x y ha
  rw [hsel]
  have hg := twoLevel_cleanup_gain_ge_counts ends hends hnoloop H x y hx hcycle hy
  change (c x : ℝ)-(c y : ℝ)+(oneCount x : ℝ)-(oneCount y : ℝ) ≤
    edgeSubset_twoLevelCleanupPotential ends H x-edgeSubset_twoLevelCleanupPotential ends H y at hg
  linarith only [hg,hheavyR,htotalR]

/-- A selected deletable coordinate reserves its singleton if cheap,or its
whole cheap-addition channel if heavy.The positive bound is proved from
actual selection and certified Bernoulli moments,without a drift oracle. -/
theorem edgeSubset_twoLevel_nonbridge_reservation
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (e : Fin m) (hxe : x e = true)
    (hwithout : (edgeSubsetGraph ends (mutateWithMask x {e})).Connected) :
    let p : ℝ := 1/(m : ℝ)
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    let K := Finset.univ.filter (fun i : Fin m => x i = false ∧ i ∉ H)
    let F := edgeSubset_twoLevelCleanupPotential ends H
    mutationMaskWeight p {e} ≤
      if e ∈ H then
        ∑ A ∈ K.powerset, mutationMaskWeight p (insert e A)*
          (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)))
      else mutationMaskWeight p {e}*
        (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x {e})) := by
  classical
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let K := Finset.univ.filter (fun i : Fin m => x i = false ∧ i ∉ H)
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let μ := fun A : MutationMask m => mutationMaskWeight p (insert e A)
  let Z := ∑ A ∈ K.powerset, μ A
  let M := ∑ A ∈ K.powerset, μ A*(A.card : ℝ)
  change mutationMaskWeight p {e} ≤
    if e ∈ H then
      ∑ A ∈ K.powerset, mutationMaskWeight p (insert e A)*
        (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)))
    else mutationMaskWeight p {e}*
      (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x {e}))
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le e.val) e.isLt
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 ≤ p := (one_div_pos.mpr hmp).le
  have hp1 : p ≤ 1 := (div_le_one hmp).mpr hmone
  have heK : e ∉ K := by
    intro he
    have hh := (Finset.mem_filter.mp he).2.1
    rw [hxe] at hh
    contradiction
  have hAK (A : MutationMask m) (hA : A ∈ K.powerset) :
      (∀ i ∈ A, x i = false) ∧ (∀ i ∈ A, i ∉ H) := by
    have hsub := Finset.mem_powerset.mp hA
    exact ⟨fun i hi => (Finset.mem_filter.mp (hsub hi)).2.1,
      fun i hi => (Finset.mem_filter.mp (hsub hi)).2.2⟩
  have hμ (A : MutationMask m) : 0 ≤ μ A := mutationMaskWeight_nonneg hp0 hp1 _
  by_cases heH : e ∈ H
  · rw [if_pos heH]
    have hpoint (A : MutationMask m) (hA : A ∈ K.powerset) :
        (2 : ℝ)-(A.card : ℝ) ≤
          F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)) := by
      obtain ⟨hz,hcheap⟩ := hAK A hA
      have h := twoLevel_nonbridge_selected_gain ends hends hnoloop H W hW penalty x hx hcycle
        e hxe hwithout A hz hcheap (Or.inl heH)
      simpa only [if_pos heH,one_add_one_eq_two] using h
    have hmoment := singleton_addition_family_moment p e K heK
    change M = p*(K.card : ℝ)*Z at hmoment
    have hZreserve : mutationMaskWeight p {e} ≤ Z := by
      have h := Finset.single_le_sum (fun A _hA => hμ A)
        (Finset.mem_powerset.mpr (Finset.empty_subset K))
      simpa only [μ,Finset.insert_empty] using h
    have hZ : 0 ≤ Z := Finset.sum_nonneg (fun A _hA => hμ A)
    have hpK : p*(K.card : ℝ) ≤ 1 := by
      have hn : K.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ K
      have hr : (K.card : ℝ) ≤ m := by exact_mod_cast hn
      calc
        p*(K.card : ℝ) = (K.card : ℝ)/(m : ℝ) := by dsimp only [p]; ring
        _ ≤ 1 := (div_le_one hmp).mpr hr
    have hscaled := mul_le_mul_of_nonneg_right hpK hZ
    have hs := Finset.sum_le_sum (s := K.powerset) (fun A hA =>
      mul_le_mul_of_nonneg_left (hpoint A hA) (hμ A))
    have heq : (∑ A ∈ K.powerset, μ A*(2-(A.card : ℝ))) = 2*Z-M := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul]
      dsimp only [Z,M]
      ring
    rw [heq] at hs
    change mutationMaskWeight p {e} ≤ ∑ A ∈ K.powerset, μ A*
      (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (insert e A)))
    nlinarith only [hs,hmoment,hscaled,hZreserve]
  · rw [if_neg heH]
    have h := twoLevel_nonbridge_selected_gain ends hends hnoloop H W hW penalty x hx hcycle
      e hxe hwithout ∅ (by simp) (by simp) (Or.inr rfl)
    have hgain : (1 : ℝ) ≤ F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x {e}) := by
      simpa only [if_neg heH,add_zero,Finset.card_empty,Nat.cast_zero,sub_zero,
        Finset.insert_empty] using h
    have hweight := mutationMaskWeight_nonneg hp0 hp1 ({e} : MutationMask m)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hgain hweight


/-- Exact selected/absent coordinate partition of the full mask expectation. -/
private theorem mask_sum_selected_absent {m : ℕ} (P : MutationMask m)
    (g : MutationMask m → ℝ) :
    (∑ M : MutationMask m, g M) =
      ∑ D ∈ P.powerset, ∑ A ∈ (Pᶜ).powerset, g (D ∪ A) := by
  classical
  have hjoin (M : MutationMask m) : (P ∩ M) ∪ (Pᶜ ∩ M) = M := by
    ext i
    by_cases hi : i ∈ P <;> simp [hi]
  calc
    (∑ M : MutationMask m, g M) =
        ∑ M : MutationMask m, g ((P ∩ M) ∪ (Pᶜ ∩ M)) :=
      Finset.sum_congr rfl (fun M _ => congrArg g (hjoin M).symm)
    _ = ∑ DA ∈ P.powerset ×ˢ (Pᶜ).powerset, g (DA.1 ∪ DA.2) := by
      refine Finset.sum_bij (fun M _ => (P ∩ M,Pᶜ ∩ M)) ?_ ?_ ?_ ?_
      · intro M _
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
          Finset.mem_powerset.mpr Finset.inter_subset_left⟩
      · intro M _ N _ he
        have h := congrArg (fun DA : MutationMask m × MutationMask m => DA.1 ∪ DA.2) he
        simpa only [hjoin] using h
      · rintro ⟨D,A⟩ hDA
        obtain ⟨hD,hA⟩ := Finset.mem_product.mp hDA
        have hDP := Finset.mem_powerset.mp hD
        have hAK := Finset.mem_powerset.mp hA
        refine ⟨D ∪ A,Finset.mem_univ _,?_⟩
        apply Prod.ext
        · ext i
          have hd : i ∈ D → i ∈ P := fun hi => hDP hi
          have ha : i ∈ A → i ∉ P := fun hi => Finset.mem_compl.mp (hAK hi)
          simp only [Finset.mem_inter,Finset.mem_union]
          tauto
        · ext i
          have hd : i ∈ D → i ∈ P := fun hi => hDP hi
          have ha : i ∈ A → i ∉ P := fun hi => Finset.mem_compl.mp (hAK hi)
          simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_compl]
          tauto
      · intro M _
        rfl
    _ = _ := Finset.sum_product _ _ _

/-- Complementary masks have nonnegative actual cleanup gain:disconnected
raw children are rejected,and accepted heavy-nondecrease forces equal heavy
count and nonincreasing edge count under the source dominating penalty. -/
private theorem twoLevel_complement_gain_nonneg
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (D A : MutationMask m) (hD : ∀ i ∈ D, x i = true)
    (hA : ∀ i ∈ A, x i = false)
    (hcomp : ¬ (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∨
      (D ∩ H).card ≤ (A ∩ H).card) :
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    0 ≤ edgeSubset_twoLevelCleanupPotential ends H x-
      edgeSubset_twoLevelCleanupPotential ends H
        (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A)) := by
  classical
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let y := mutateWithMask x (D ∪ A)
  let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let F := edgeSubset_twoLevelCleanupPotential ends H
  change 0 ≤ F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A))
  have hWpos : 0 < W := lt_of_le_of_lt (Nat.cast_nonneg m) hW
  have hw (i : Fin m) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs
    · exact hWpos.le
    · norm_num
  by_cases ha : Accepts (edgeSubsetFitness ends w penalty) x y
  · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A) = y :=
      elitistSelect_of_accepts _ x y ha
    obtain ⟨hy,hcost⟩ := edgeSubset_selected_connected_cost_le ends w hw penalty hpenalty x hx (D ∪ A)
    rw [hsel] at hy hcost
    change C y ≤ C x at hcost
    have hba : (D ∩ H).card ≤ (A ∩ H).card := by
      rcases hcomp with hn | h
      · exact False.elim (hn hy)
      · exact h
    have hbal := selected_absent_block_count_balance x D A H hD hA
    rw [Finset.inter_comm H D,Finset.inter_comm H A] at hbal
    change c y+(D ∩ H).card = c x+(A ∩ H).card at hbal
    have hge : c x ≤ c y := by omega
    have hformula (z : BitString m) : C z = (oneCount z : ℝ)+(W-1)*(c z : ℝ) :=
      twoLevel_cost_formula H W z
    have heq : c y = c x := by
      by_contra hn
      have hstep : c x+1 ≤ c y := by omega
      have hr : (c x : ℝ)+1 ≤ c y := by exact_mod_cast hstep
      have hmul := mul_le_mul_of_nonneg_left hr hWpos.le
      have hsub : H.filter (fun i => y i = true) ⊆
          Finset.univ.filter (fun i : Fin m => y i = true) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      have hcyN : c y ≤ oneCount y := by
        simpa only [c,Finset.card_filter,oneCount,bitValue] using Finset.card_le_card hsub
      have hcy : (c y : ℝ) ≤ oneCount y := by exact_mod_cast hcyN
      have hcountx : (oneCount x : ℝ) ≤ m := by exact_mod_cast oneCount_le x
      have hcx : 0 ≤ (c x : ℝ) := Nat.cast_nonneg _
      rw [hformula,hformula] at hcost
      nlinarith only [hcost,hmul,hcy,hcountx,hcx,hW]
    have hones : (oneCount y : ℝ) ≤ oneCount x := by
      rw [hformula,hformula,heq] at hcost
      linarith only [hcost]
    have hg := twoLevel_cleanup_gain_ge_counts ends hends hnoloop H x y hx hcycle hy
    change (c x : ℝ)-(c y : ℝ)+(oneCount x : ℝ)-(oneCount y : ℝ) ≤ F x-F y at hg
    rw [hsel]
    rw [heq] at hg
    linarith only [hg,hones]
  · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x (D ∪ A) = x :=
      elitistSelect_of_rejects _ x y ha
    rw [hsel]
    simp only [sub_self,le_refl]

/-- All deletion classes are nonnegative,and every selected deletable
coordinate reserves its entire singleton-deletion class once. -/
private theorem twoLevel_deletion_class_bounds
    {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    let p : ℝ := 1/(m : ℝ)
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    let P := Finset.univ.filter (fun i : Fin m => x i = true)
    let K := Pᶜ
    let F := edgeSubset_twoLevelCleanupPotential ends H
    let g := fun M : MutationMask m => mutationMaskWeight p M*
      (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x M))
    let L := Finset.univ.filter (fun e : Fin m => x e = true ∧
      (edgeSubsetGraph ends (mutateWithMask x {e})).Connected)
    (∀ D ∈ P.powerset, 0 ≤ ∑ A ∈ K.powerset, g (D ∪ A)) ∧
      ∀ e ∈ L, mutationMaskWeight p {e} ≤ ∑ A ∈ K.powerset, g ({e} ∪ A) := by
  classical
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let P := Finset.univ.filter (fun i : Fin m => x i = true)
  let K := Pᶜ
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let g := fun M : MutationMask m => mutationMaskWeight p M*
    (F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x M))
  let C := fun D : MutationMask m => ∑ A ∈ K.powerset, g (D ∪ A)
  let L := Finset.univ.filter (fun e : Fin m => x e = true ∧
    (edgeSubsetGraph ends (mutateWithMask x {e})).Connected)
  let KC := Finset.univ.filter (fun i : Fin m => x i = false ∧ i ∉ H)
  change (∀ D ∈ P.powerset, 0 ≤ C D) ∧ ∀ e ∈ L, mutationMaskWeight p {e} ≤ C {e}
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ p := (one_div_pos.mpr hmp).le
  have hp1 : p ≤ 1 := (div_le_one hmp).mpr (by exact_mod_cast hm)
  have hD (D : MutationMask m) (hDP : D ∈ P.powerset) : ∀ i ∈ D, x i = true := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hDP hi)).2
  have hK (i : Fin m) (hi : i ∈ K) : x i = false := by
    have hn : i ∉ P := Finset.mem_compl.mp hi
    cases hh : x i
    · rfl
    · exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hA (A : MutationMask m) (hAK : A ∈ K.powerset) : ∀ i ∈ A, x i = false :=
    fun i hi => hK i (Finset.mem_powerset.mp hAK hi)
  have hpoint (D : MutationMask m) (hDP : D ∈ P.powerset)
      (A : MutationMask m) (hAK : A ∈ K.powerset)
      (hc : ¬ (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∨
        (D ∩ H).card ≤ (A ∩ H).card) : 0 ≤ g (D ∪ A) :=
    mul_nonneg (mutationMaskWeight_nonneg hp0 hp1 _) (twoLevel_complement_gain_nonneg
      ends hends hnoloop H W hW penalty hpenalty x hx hcycle D A (hD D hDP) (hA A hAK) hc)
  have hC (D : MutationMask m) (hDP : D ∈ P.powerset) : 0 ≤ C D := by
    by_cases hb : 0 < (D ∩ H).card
    · let S := K.powerset.filter (fun A =>
        (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected ∧
          (A ∩ H).card ≤ (D ∩ H).card-1)
      have hs := edgeSubset_twoLevel_heavy_decrease_channel_nonneg hm ends hends hnoloop
        H W hW penalty x hx hcycle D K (hD D hDP) hK hb
      change 0 ≤ ∑ A ∈ S, g (D ∪ A) at hs
      apply hs.trans
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro A hAK hnS
      by_cases hy : (edgeSubsetGraph ends (mutateWithMask x (D ∪ A))).Connected
      · have hba : (D ∩ H).card ≤ (A ∩ H).card := by
          by_contra hn
          have hcap : (A ∩ H).card ≤ (D ∩ H).card-1 := by omega
          exact hnS (Finset.mem_filter.mpr ⟨hAK,hy,hcap⟩)
        exact hpoint D hDP A hAK (Or.inr hba)
      · exact hpoint D hDP A hAK (Or.inl hy)
    · apply Finset.sum_nonneg
      intro A hAK
      exact hpoint D hDP A hAK (Or.inr (by omega))
  refine ⟨hC,?_⟩
  intro e heL
  obtain ⟨hxe,hwithout⟩ := (Finset.mem_filter.mp heL).2
  have heP : ({e} : MutationMask m) ∈ P.powerset :=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxe⟩))
  have hreserve := edgeSubset_twoLevel_nonbridge_reservation ends hends hnoloop H W hW
    penalty x hx hcycle e hxe hwithout
  change mutationMaskWeight p {e} ≤
    if e ∈ H then ∑ A ∈ KC.powerset, g (insert e A) else g {e} at hreserve
  by_cases heH : e ∈ H
  · rw [if_pos heH] at hreserve
    have hCK : KC ⊆ K := by
      intro i hi
      apply Finset.mem_compl.mpr
      intro hiP
      have ht := (Finset.mem_filter.mp hiP).2
      have hf := (Finset.mem_filter.mp hi).2.1
      rw [ht] at hf
      contradiction
    have hsub : KC.powerset ⊆ K.powerset := Finset.powerset_mono.mpr hCK
    have hs : (∑ A ∈ KC.powerset, g ({e} ∪ A)) ≤ C {e} := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro A hAK hnC
      have hne : A ∩ H ≠ ∅ := by
        intro hempty
        apply hnC
        apply Finset.mem_powerset.mpr
        intro i hiA
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA A hAK i hiA,?_⟩
        intro hiH
        have hi : i ∈ A ∩ H := Finset.mem_inter.mpr ⟨hiA,hiH⟩
        rw [hempty] at hi
        exact Finset.notMem_empty _ hi
      have hpos : 0 < (A ∩ H).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hb : (({e} : MutationMask m) ∩ H).card = 1 := by simp [heH]
      exact hpoint {e} heP A hAK (Or.inr (by omega))
    simpa only [Finset.singleton_union] using hreserve.trans hs
  · rw [if_neg heH] at hreserve
    apply hreserve.trans
    have hb : (({e} : MutationMask m) ∩ H).card = 0 := by simp [heH]
    have hs := Finset.single_le_sum (fun A hAK => hpoint {e} heP A hAK
      (Or.inr (by omega))) (Finset.mem_powerset.mpr (Finset.empty_subset K))
    simpa only [Finset.union_empty] using hs

/-- Actual all-radius independent-bit cleanup drift for dominant two-level
weights is at least three exact singleton masses.No graph-cardinality,
acceptance,channel,drift or trajectory oracle is supplied. -/
theorem edgeSubset_independent_twoLevel_cleanup_drift
    {V : Type*} [Fintype V] {m : ℕ} (hm : 4 ≤ m)
    (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    let p : ℝ := 1/(m : ℝ)
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    3*(p*(1-p)^(m-1)) ≤ driftAt (law.transition (edgeSubsetFitness ends w penalty))
      (edgeSubset_twoLevelCleanupPotential ends H) x := by
  classical
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  have hmpos : 0 < m := by omega
  have hmp : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hp0 : 0 ≤ p := (one_div_pos.mpr hmp).le
  have hp1 : p ≤ 1 := (div_le_one hmp).mpr (by exact_mod_cast (show 1 ≤ m by omega))
  let law := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1
  let fit := edgeSubsetFitness ends w penalty
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let P := Finset.univ.filter (fun i : Fin m => x i = true)
  let K := Pᶜ
  let L := Finset.univ.filter (fun e : Fin m => x e = true ∧
    (edgeSubsetGraph ends (mutateWithMask x {e})).Connected)
  let g := fun M : MutationMask m => mutationMaskWeight p M*(F x-F (selectedAfterMask fit x M))
  let C := fun D : MutationMask m => ∑ A ∈ K.powerset, g (D ∪ A)
  let qs := p*(1-p)^(m-1)
  have hb := twoLevel_deletion_class_bounds hmpos ends hends hnoloop H W hW penalty hpenalty x hx hcycle
  change (∀ D ∈ P.powerset, 0 ≤ C D) ∧ ∀ e ∈ L, mutationMaskWeight p {e} ≤ C {e} at hb
  obtain ⟨hC,hreserve⟩ := hb
  have hcard : 3 ≤ L.card := by
    refine (edgeSubset_cyclic_deletable_card ends x hx hcycle).trans_eq ?_
    congr 1
    ext e
    simp only [L,Finset.mem_filter,Finset.mem_univ,true_and]
  have hq : 0 ≤ qs := mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hqs (e : Fin m) : mutationMaskWeight p {e} = qs := mutationMaskWeight_singleton p e
  let DS := L.image (fun e => ({e} : MutationMask m))
  have hsub : DS ⊆ P.powerset := by
    intro D hD
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩))
  have hsum : (L.card : ℝ)*qs ≤ ∑ D ∈ DS, C D := by
    calc
      (L.card : ℝ)*qs = ∑ e ∈ L, qs := by simp
      _ ≤ ∑ e ∈ L, C {e} := by
        apply Finset.sum_le_sum
        intro e he
        rw [← hqs e]
        exact hreserve e he
      _ = ∑ D ∈ DS, C D := by
        dsimp only [DS]
        rw [Finset.sum_image (by intro a _ b _ hab; exact Finset.singleton_injective hab)]
  have hmask : 3*qs ≤ ∑ M : MutationMask m, g M := by
    calc
      3*qs ≤ (L.card : ℝ)*qs := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq
      _ ≤ ∑ D ∈ DS, C D := hsum
      _ ≤ ∑ D ∈ P.powerset, C D :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun D hD _ => hC D hD)
      _ = ∑ M : MutationMask m, g M := (mask_sum_selected_absent P g).symm
  have hdrift : (∑ M : MutationMask m, g M) = driftAt (law.transition fit) F x := by
    change (∑ M, mutationMaskWeight p M*(F x-F (selectedAfterMask fit x M))) =
      F x-∑ y, pushforwardWeight law.weight (selectedAfterMask fit x) y*F y
    rw [pushforwardWeight_expectation]
    change (∑ M, mutationMaskWeight p M*(F x-F (selectedAfterMask fit x M))) =
      F x-∑ M, mutationMaskWeight p M*F (selectedAfterMask fit x M)
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,mutationMaskWeight_sum,one_mul]
  change 3*qs ≤ driftAt (law.transition fit) F x
  exact hmask.trans_eq hdrift



/-- Dominant two-level cost ordering prevents an increase in heavy count. -/
private theorem twoLevel_heavy_count_le_of_cost_le
    {m : ℕ} (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W)
    (x y : BitString m)
    (hcost : (∑ i, if y i then (if i ∈ H then W else 1) else 0) ≤
      ∑ i, if x i then (if i ∈ H then W else 1) else 0) :
    (H.filter (fun i => y i = true)).card ≤ (H.filter (fun i => x i = true)).card := by
  classical
  let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
  change c y ≤ c x
  by_contra hn
  have hstep : c x+1 ≤ c y := by omega
  have hr : (c x : ℝ)+1 ≤ c y := by exact_mod_cast hstep
  have hWpos : 0 < W := lt_of_le_of_lt (Nat.cast_nonneg m) hW
  have hmul := mul_le_mul_of_nonneg_left hr hWpos.le
  have hsub : H.filter (fun i => y i = true) ⊆
      Finset.univ.filter (fun i : Fin m => y i = true) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have hcyN : c y ≤ oneCount y := by
    simpa only [c,Finset.card_filter,oneCount,bitValue] using Finset.card_le_card hsub
  have hcy : (c y : ℝ) ≤ oneCount y := by exact_mod_cast hcyN
  have hcountx : (oneCount x : ℝ) ≤ m := by exact_mod_cast oneCount_le x
  have hcx : 0 ≤ (c x : ℝ) := Nat.cast_nonneg _
  rw [twoLevel_cost_formula,twoLevel_cost_formula] at hcost
  change (oneCount y : ℝ)+(W-1)*(c y : ℝ) ≤
    (oneCount x : ℝ)+(W-1)*(c x : ℝ) at hcost
  nlinarith only [hcost,hmul,hcy,hcountx,hcx,hW]

/-- Every actual two-coordinate selected mutation has nonnegative gain for
the same dominant two-level cleanup potential used by independent bits. -/
private theorem twoLevel_pair_cleanup_gain_nonneg
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic)
    (M : MutationMask m) (hM : M.card = 2) :
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    0 ≤ edgeSubset_twoLevelCleanupPotential ends H x-
      edgeSubset_twoLevelCleanupPotential ends H
        (selectedAfterMask (edgeSubsetFitness ends w penalty) x M) := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hM
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  let y := mutateWithMask x {i,j}
  let C := fun z : BitString m => ∑ k, if z k then w k else 0
  let F := edgeSubset_twoLevelCleanupPotential ends H
  change 0 ≤ F x-F (selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j})
  have hWpos : 0 < W := lt_of_le_of_lt (Nat.cast_nonneg m) hW
  have hw (k : Fin m) : 0 < w k := by
    dsimp only [w]
    split_ifs
    · exact hWpos
    · norm_num
  by_cases ha : Accepts (edgeSubsetFitness ends w penalty) x y
  · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j} = y :=
      elitistSelect_of_accepts _ x y ha
    obtain ⟨hy,hcost⟩ := edgeSubset_selected_connected_cost_le ends w (fun k => (hw k).le)
      penalty hpenalty x hx {i,j}
    rw [hsel] at hy hcost
    change C y ≤ C x at hcost
    have hbal := pair_toggle_oneCount_balance x i j hij
    change oneCount y+bitValue (x i)+bitValue (x j) =
      oneCount x+bitValue (!(x i))+bitValue (!(x j)) at hbal
    have hones : oneCount y ≤ oneCount x := by
      by_cases hb : x i = false ∧ x j = false
      · have hp (k : Fin m) :
            (if y k then w k else 0) = (if x k then w k else 0)+
              (if k = i then w i else 0)+(if k = j then w j else 0) := by
          by_cases hki : k = i
          · subst k
            simp [y,mutateWithMask,hb.1,hij]
          · by_cases hkj : k = j
            · subst k
              simp [y,mutateWithMask,hb.2,hij.symm]
            · simp [y,mutateWithMask,hki,hkj]
        have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun k _ => hp k)
        have hcosteq : C y = C x+w i+w j := by
          simpa [C,Finset.sum_add_distrib] using hsum
        exfalso
        linarith only [hcost,hcosteq,hw i,hw j]
      · cases hi : x i <;> cases hj : x j
        · exact False.elim (hb ⟨hi,hj⟩)
        all_goals
          simp [hi,hj] at hbal
          omega
    have hheavy := twoLevel_heavy_count_le_of_cost_le H W hW x y hcost
    have hheavyR : ((H.filter (fun k => y k = true)).card : ℝ) ≤
        (H.filter (fun k => x k = true)).card := by exact_mod_cast hheavy
    have honesR : (oneCount y : ℝ) ≤ oneCount x := by exact_mod_cast hones
    have hg := twoLevel_cleanup_gain_ge_counts ends hends hnoloop H x y hx hcycle hy
    rw [hsel]
    change 0 ≤ F x-F y
    change _ ≤ F x-F y at hg
    linarith only [hg,hheavyR,honesR]
  · have hsel : selectedAfterMask (edgeSubsetFitness ends w penalty) x {i,j} = x :=
      elitistSelect_of_rejects _ x y ha
    rw [hsel]
    simp only [sub_self,le_refl]

/-- Actual all-radius zero-to-two cleanup drift for dominant two-level
weights is at least three exact independent singleton masses.The same
potential and original empty-mask redistribution are used throughout. -/
theorem edgeSubset_zeroToTwo_twoLevel_cleanup_drift
    {V : Type*} [Fintype V] {m : ℕ} (hm : 4 ≤ m)
    (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W) (penalty : ℝ)
    (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (x : BitString m) (hx : (edgeSubsetGraph ends x).Connected)
    (hcycle : ¬ (edgeSubsetGraph ends x).IsAcyclic) :
    let p : ℝ := 1/(m : ℝ)
    let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
    let law := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p
      (by change (0 : ℝ) ≤ 1/(m : ℝ); positivity)
      (by
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        change 1/(m : ℝ) ≤ 1
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hmR
        simpa only [div_one] using h)
    3*(p*(1-p)^(m-1)) ≤ driftAt (law.transition (edgeSubsetFitness ends w penalty))
      (edgeSubset_twoLevelCleanupPotential ends H) x := by
  classical
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun i => if i ∈ H then W else 1
  have hmpos : 0 < m := by omega
  have hmp : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hp0 : 0 ≤ p := (one_div_pos.mpr hmp).le
  have hp1 : p ≤ 1 := (div_le_one hmp).mpr (by exact_mod_cast (show 1 ≤ m by omega))
  let I := StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1
  let Q := StaticUnaryUnbiasedMutation.uniformTwoBitLaw (m := m) (by omega)
  let Z := StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1
  let fit := edgeSubsetFitness ends w penalty
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let next := selectedAfterMask fit x
  let a := (1-p)^m
  have hdrop (law : StaticUnaryUnbiasedMutation m) :
      (∑ M, law.weight M*(F x-F (next M))) = driftAt (law.transition fit) F x := by
    change (∑ M, law.weight M*(F x-F (next M))) =
      F x-∑ y, pushforwardWeight law.weight next y*F y
    rw [pushforwardWeight_expectation]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,law.weight_sum,one_mul]
  have hpair : 0 ≤ driftAt (Q.transition fit) F x := by
    rw [← hdrop Q]
    apply Finset.sum_nonneg
    intro M _
    by_cases hM : M.card = 2
    · exact mul_nonneg (Q.weight_nonneg M)
        (twoLevel_pair_cleanup_gain_nonneg ends hends hnoloop H W hW penalty hpenalty x hx hcycle M hM)
    · have hz : Q.weight M = 0 := by
        change (StaticUnaryUnbiasedMutation.uniformTwoBitLaw (m := m) (by omega)).weight M = 0
        rw [StaticUnaryUnbiasedMutation.uniformTwoBitLaw_weight,if_neg hM]
      rw [hz,zero_mul]
  have he (M : MutationMask m) :
      (if M.card = 0 then 0 else I.weight M)*(F x-F (next M)) =
        I.weight M*(F x-F (next M)) := by
    by_cases hM : M.card = 0
    · have hempty : M = ∅ := Finset.card_eq_zero.mp hM
      subst M
      simp [next,selectedAfterMask,elitistSelect]
    · rw [if_neg hM]
  have hempty : I.weight ∅ = a := by
    simp [I,StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,a]
  have hidentity : driftAt (Z.transition fit) F x =
      driftAt (I.transition fit) F x+a*driftAt (Q.transition fit) F x := by
    rw [← hdrop Z,← hdrop I,← hdrop Q]
    change (∑ M, ((if M.card = 0 then 0 else I.weight M)+
      I.weight ∅*Q.weight M)*(F x-F (next M))) = _
    simp_rw [add_mul,mul_assoc,he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hempty]
  have hi := edgeSubset_independent_twoLevel_cleanup_drift hm ends hends hnoloop
    H W hW penalty hpenalty x hx hcycle
  change 3*(p*(1-p)^(m-1)) ≤ driftAt (I.transition fit) F x at hi
  change 3*(p*(1-p)^(m-1)) ≤ driftAt (Z.transition fit) F x
  rw [hidentity]
  exact hi.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _) hpair))




/-- The shared cleanup potential is at most m-1 below an actual TREE cost.
The cyclic heavy-count deficit follows from cost ordering,not an oracle. -/
private theorem twoLevel_cleanup_le_tree_sublevel
    {V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m)
    (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W)
    (t x : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (hx : (edgeSubsetGraph ends x).Connected)
    (hcost : (∑ i, if x i then (if i ∈ H then W else 1) else 0) ≤
      ∑ i, if t i then (if i ∈ H then W else 1) else 0) :
    edgeSubset_twoLevelCleanupPotential ends H x ≤ (m : ℝ)-1 := by
  classical
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hxt : (edgeSubsetGraph ends x).IsTree
  · rw [edgeSubset_twoLevelCleanupPotential,if_pos hxt]
    linarith only [hmR]
  · let c := fun z : BitString m => (H.filter (fun i => z i = true)).card
    have htcount : oneCount t+1 = Nat.card V := by
      have h := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at h
      exact h
    have hxcount : Nat.card V ≤ oneCount x := by
      by_contra hn
      apply hxt
      apply SimpleGraph.isTree_iff_connected_and_card.mpr
      refine ⟨hx,?_⟩
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop]
      have h := hx.card_vert_le_card_edgeSet_add_one
      rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at h
      omega
    have hc : c x < c t := by
      by_contra hn
      have hle : c t ≤ c x := by omega
      have hleR : (c t : ℝ) ≤ c x := by exact_mod_cast hle
      have hW1 : 0 ≤ W-1 := by linarith only [hW,hmR]
      have hmul := mul_le_mul_of_nonneg_left hleR hW1
      have hn : (oneCount t : ℝ)+1 ≤ oneCount x := by
        exact_mod_cast (show oneCount t+1 ≤ oneCount x by omega)
      rw [twoLevel_cost_formula,twoLevel_cost_formula] at hcost
      change (oneCount x : ℝ)+(W-1)*(c x : ℝ) ≤
        (oneCount t : ℝ)+(W-1)*(c t : ℝ) at hcost
      linarith only [hcost,hmul,hn]
    have hsub : H.filter (fun i => t i = true) ⊆
        Finset.univ.filter (fun i : Fin m => t i = true) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    have hct : c t ≤ oneCount t := by
      simpa only [c,Finset.card_filter,oneCount,bitValue] using Finset.card_le_card hsub
    have hmx : oneCount x ≤ m := oneCount_le x
    have hcap : c x+(oneCount x-(Nat.card V-1)) ≤ m-1 := by omega
    have hcapR : ((c x+(oneCount x-(Nat.card V-1)) : ℕ) : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by
      exact_mod_cast hcap
    rw [Nat.cast_sub hm,Nat.cast_one] at hcapR
    rw [edgeSubset_twoLevelCleanupPotential,if_neg hxt]
    exact hcapR

/-- Literal ANY-TREE cleanup for both unchanged standard named laws on
dominant real two-level weights.The actual F_abs drift certificate and its
uniform inverse-pair-mass bound hold below an initial TREE cost.No optimizer,
drift,continuation,return-mean or algorithmic progress oracle is supplied. -/
theorem edgeSubset_standard_twoLevel_tree_cleanup_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hm : 4 ≤ m) (H : MutationMask m) (W : ℝ) (hW : (m : ℝ) < W)
    (penalty : ℝ) (hpenalty : (∑ i : Fin m, if i ∈ H then W else 1) < penalty)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrate : p = 1/(m : ℝ))
    (law : StaticUnaryUnbiasedMutation m)
    (hstandard : law = StaticUnaryUnbiasedMutation.independentBitLaw (n := m) p hp0 hp1 ∨
      law = StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1)
    (i j : Fin m) (hij : i ≠ j)
    (t x : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (hx : (edgeSubsetGraph ends x).Connected)
    (hcost : (∑ k, if x k then (if k ∈ H then W else 1) else 0) ≤
      ∑ k, if t k then (if k ∈ H then W else 1) else 0) :
    let w : Fin m → ℝ := fun k => if k ∈ H then W else 1
    let P := law.transition (edgeSubsetFitness ends w penalty)
    let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
    runtimeSup P T x ≤ ENNReal.ofReal
      ((3*(p*(1-p)^(m-1)))⁻¹*edgeSubset_twoLevelCleanupPotential ends H x) ∧
      runtimeSup P T x ≤ ENNReal.ofReal ((law.weight {i,j})⁻¹) := by
  classical
  subst p
  let p : ℝ := 1/(m : ℝ)
  let w : Fin m → ℝ := fun k => if k ∈ H then W else 1
  let fit := edgeSubsetFitness ends w penalty
  let P := law.transition fit
  let F := edgeSubset_twoLevelCleanupPotential ends H
  let G := fun z : BitString m => if (edgeSubsetGraph ends z).Connected then F z else 0
  let T : Set (BitString m) := {z | (edgeSubsetGraph ends z).IsTree}
  let A : Set (BitString m) := {z | ¬ (edgeSubsetGraph ends z).Connected ∨ (edgeSubsetGraph ends z).IsTree}
  let δ := 3*(p*(1-p)^(m-1))
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hp : 0 < p := one_div_pos.mpr hm0
  have hplt : p < 1 := by
    apply (div_lt_one hm0).mpr
    linarith only [hmR]
  have hδ : 0 < δ := mul_pos (by norm_num) (mul_pos hp (pow_pos (sub_pos.mpr hplt) _))
  have hWpos : 0 < W := hm0.trans hW
  have hw (k : Fin m) : 0 < w k := by
    dsimp only [w]
    split_ifs
    · exact hWpos
    · norm_num
  have hP : IsStochastic P := law.transition_stochastic fit
  have hFnonneg (z : BitString m) : 0 ≤ F z := by
    dsimp only [F,edgeSubset_twoLevelCleanupPotential]
    split_ifs <;> positivity
  have hGnonneg (z : BitString m) : 0 ≤ G z := by
    by_cases hz : (edgeSubsetGraph ends z).Connected
    · change 0 ≤ if (edgeSubsetGraph ends z).Connected then F z else 0
      rw [if_pos hz]
      exact hFnonneg z
    · change 0 ≤ if (edgeSubsetGraph ends z).Connected then F z else 0
      rw [if_neg hz]
  have hGzero (z : BitString m) (hz : z ∈ A) : G z = 0 := by
    rcases hz with hn | ht
    · exact if_neg hn
    · simp only [G,F,edgeSubset_twoLevelCleanupPotential,if_pos ht,ite_self]
  have hdrift (z : BitString m) (hz : z ∉ A) : δ ≤ driftAt P G z := by
    have hc : (edgeSubsetGraph ends z).Connected := by
      by_contra hn
      exact hz (Or.inl hn)
    have hcy : ¬ (edgeSubsetGraph ends z).IsAcyclic := by
      intro h
      exact hz (Or.inr ⟨hc,h⟩)
    have hd : δ ≤ driftAt P F z := by
      change 3*(p*(1-p)^(m-1)) ≤ driftAt (law.transition fit) F z
      rcases hstandard with rfl | rfl
      · exact edgeSubset_independent_twoLevel_cleanup_drift hm ends hends hnoloop H W hW penalty hpenalty z hc hcy
      · exact edgeSubset_zeroToTwo_twoLevel_cleanup_drift hm ends hends hnoloop H W hW penalty hpenalty z hc hcy
    let next := selectedAfterMask fit z
    have hnext (M : MutationMask m) : (edgeSubsetGraph ends (next M)).Connected :=
      (edgeSubset_selected_connected_cost_le ends w (fun k => (hw k).le)
        penalty hpenalty z hc M).1
    have hGnext (M : MutationMask m) : G (next M) = F (next M) := if_pos (hnext M)
    have he : driftAt P G z = driftAt P F z := by
      change G z-∑ y, pushforwardWeight law.weight next y*G y =
        F z-∑ y, pushforwardWeight law.weight next y*F y
      rw [show G z = F z from if_pos hc,pushforwardWeight_expectation,pushforwardWeight_expectation]
      simp_rw [hGnext]
    exact hd.trans_eq he.symm
  have hbound := additiveDrift_runtimeSup_le P A G δ hP hδ hGnonneg hGzero hdrift x
  have he : runtimeSup P A x = runtimeSup P T x := by
    unfold runtimeSup
    congr 1
    funext N
    exact congrArg ENNReal.ofReal (edgeSubset_finiteHorizon_congr_on_connected
      ends w hw penalty hpenalty law A T (by
        intro z hz
        constructor
        · intro h
          rcases h with hn | ht
          · exact False.elim (hn hz)
          · exact ht
        · intro ht
          exact Or.inr ht) N x hx)
  rw [he] at hbound
  change runtimeSup P T x ≤ ENNReal.ofReal (δ⁻¹*G x) at hbound
  rw [show G x = F x from if_pos hx] at hbound
  have hq : 0 < law.weight {i,j} ∧ law.weight {i,j}*((m : ℝ)-1) ≤ δ := by
    have hqs : p*(1-p)^(m-1) =
        (1-p)^(m-2)*(((m : ℝ)-1)/(m : ℝ)^2) := by
      have hf : p*(1-p) = ((m : ℝ)-1)/(m : ℝ)^2 := by
        dsimp only [p]
        field_simp [hm0.ne']
      rw [show m-1 = (m-2)+1 by omega,pow_succ]
      calc
        p*((1-p)^(m-2)*(1-p)) = (1-p)^(m-2)*(p*(1-p)) := by ring
        _ = _ := by rw [hf]
    rcases hstandard with rfl | rfl
    · have hpair : (StaticUnaryUnbiasedMutation.independentBitLaw p hp0 hp1).weight {i,j} =
          p^2*(1-p)^(m-2) := by
        simp [StaticUnaryUnbiasedMutation.independentBitLaw,mutationMaskWeight,Finset.card_pair hij]
      refine ⟨?_,?_⟩
      · rw [hpair]
        exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hplt) _)
      · rw [hpair]
        have hs : p*((m : ℝ)-1) = 1-p := by
          dsimp only [p]
          field_simp [hm0.ne']
        have hscale : p^2*(1-p)^(m-2)*((m : ℝ)-1) = p*(1-p)^(m-1) := by
          rw [show m-1 = (m-2)+1 by omega,pow_succ,← hs]
          ring
        rw [hscale]
        change p*(1-p)^(m-1) ≤ 3*(p*(1-p)^(m-1))
        have hn := mul_nonneg hp.le (pow_nonneg (sub_pos.mpr hplt).le (m-1))
        linarith only [hn]
    · obtain ⟨_hs,hpair,_hmin⟩ :=
        StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_standard_pair_min hm i j hij
      have hpositive := (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw_mask_probabilities
        (m := m) (by omega) p hp0 hp1).2 hp hplt
      refine ⟨hpositive {i,j} (by simp),?_⟩
      change (StaticUnaryUnbiasedMutation.zeroToTwoBitLaw (m := m) (by omega) p hp0 hp1).weight {i,j}*
        ((m : ℝ)-1) ≤ 3*(p*(1-p)^(m-1))
      rw [hpair,hqs]
      have hf : ((3*(m : ℝ)-2)/(m : ℝ)^3)*((m : ℝ)-1) ≤
          3*(((m : ℝ)-1)/(m : ℝ)^2) := by
        have he : ((3*(m : ℝ)-2)/(m : ℝ)^3)*((m : ℝ)-1) =
            3*(((m : ℝ)-1)/(m : ℝ)^2)-2*((m : ℝ)-1)/(m : ℝ)^3 := by
          field_simp [hm0.ne']
        rw [he]
        have hn : 0 ≤ 2*((m : ℝ)-1)/(m : ℝ)^3 := div_nonneg
          (mul_nonneg (by norm_num) (by linarith only [hmR])) (pow_nonneg hm0.le _)
        linarith only [hn]
      have hs := mul_le_mul_of_nonneg_left hf (pow_nonneg (sub_pos.mpr hplt).le (m-2))
      nlinarith only [hs]
  have hcap : F x ≤ (m : ℝ)-1 :=
    twoLevel_cleanup_le_tree_sublevel (by omega) ends hends hnoloop H W hW t x ht hx hcost
  have hreal : δ⁻¹*F x ≤ (law.weight {i,j})⁻¹ := by
    calc
      δ⁻¹*F x = F x/δ := by ring
      _ ≤ ((m : ℝ)-1)/δ := div_le_div_of_nonneg_right hcap hδ.le
      _ ≤ 1/(law.weight {i,j}) := (div_le_div_iff₀ hδ hq.1).mpr (by nlinarith only [hq.2])
      _ = _ := one_div _
  change runtimeSup P T x ≤ ENNReal.ofReal (δ⁻¹*F x) ∧
    runtimeSup P T x ≤ ENNReal.ofReal ((law.weight {i,j})⁻¹)
  exact ⟨hbound,hbound.trans (ENNReal.ofReal_le_ofReal hreal)⟩




/-- Two simple undirected edges cannot contain a cycle,whose distinct edge
set has cardinality at least three. -/
private theorem two_single_edges_acyclic {V : Type*} (e f : Sym2 V) :
    (SimpleGraph.fromEdgeSet {e} ⊔ SimpleGraph.fromEdgeSet {f}).IsAcyclic := by
  classical
  intro v p hp
  have hcard : 3 ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,SimpleGraph.Walk.length_edges]
    exact hp.three_le_length
  have hsub : p.edges.toFinset ⊆ ({e,f} : Finset (Sym2 V)) := by
    intro g hg
    have he := p.edges_subset_edgeSet (List.mem_toFinset.mp hg)
    rw [SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_fromEdgeSet,
      SimpleGraph.edgeSet_fromEdgeSet] at he
    rcases he with he | he
    · exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp he.1))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp he.1)))
  have hb := Finset.card_le_card hsub
  have ht : ({e,f} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
  omega

/-- A fixed absent addition has a feasible deletion different from any
specified selected coordinate:force that coordinate to remain in the
retained forest and reuse the certified fixed-added-edge exchange. -/
private theorem edgeSubset_tree_second_pair_exchange
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (t : BitString m) (ht : (edgeSubsetGraph ends t).IsTree)
    (i j : Fin m) (hti : t i = true) (htj : t j = false) :
    ∃ k : Fin m, t k = true ∧ k ≠ i ∧
      (edgeSubsetGraph ends (mutateWithMask t {k,j})).IsTree := by
  classical
  let E := fun k : Fin m => s((ends k).1,(ends k).2)
  let T := edgeSubsetGraph ends t
  let H := SimpleGraph.fromEdgeSet {E i}
  have hmem (z : BitString m) (e : Sym2 V) :
      e ∈ (edgeSubsetGraph ends z).edgeSet ↔ ∃ k, z k = true ∧ E k = e :=
    edgeSubset_edge_mem_iff ends hnoloop z e
  have hi : E i ∈ T.edgeSet := (hmem t _).mpr ⟨i,hti,rfl⟩
  have hHT : H ≤ T := by
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    simpa only [Set.mem_singleton_iff.mp he.1] using hi
  have hj : E j ∉ T.edgeSet := by
    intro he
    obtain ⟨k,hk,hke⟩ := (hmem t _).mp he
    have hkj : k = j := hends hke
    subst k
    rw [htj] at hk
    contradiction
  have hjdiag : ¬ (E j).IsDiag := by
    simpa only [E,Sym2.mk_isDiag_iff] using hnoloop j
  obtain ⟨e,heT,heH,heTree⟩ := tree_exists_exchange_of_fixed_added_edge T H ht hHT
    (E j) hj hjdiag (two_single_edges_acyclic (E i) (E j))
  obtain ⟨k,hkt,hke⟩ := (hmem t e).mp heT
  have hki : k ≠ i := by
    intro h
    subst k
    apply heH
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨?_,?_⟩
    · exact Set.mem_singleton_iff.mpr hke.symm
    · simpa only [← hke,E,Sym2.mem_diagSet,Sym2.mk_isDiag_iff] using hnoloop i
  refine ⟨k,hkt,hki,?_⟩
  rw [edgeSubset_pair_graph_eq ends hends hnoloop t k j hkt htj]
  simpa only [T,← hke,E] using heTree

/-- Construct the attained maximum edge weight and prove a doubled actual
pair-gain lower bound for a TREE parent and connected comparison.The second
distinct feasible exchange and both disjoint mask families are constructed;
all size-two masks of the original source selector are retained.No maximum,
matching,second-exchange or progress oracle is supplied.This is an
initialization-gain fragment,not a runtime or physical-count endpoint. -/
theorem edgeSubset_exists_double_exchange_pair_gain_bound
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hm : 0 < m) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (penalty : ℝ) (hpenalty : (∑ i, w i) < penalty) :
    ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
      ∀ (t o : BitString m), (edgeSubsetGraph ends t).IsTree →
        (edgeSubsetGraph ends o).Connected →
        let C := fun z : BitString m => ∑ i, if z i then w i else 0
        let ν : ℝ := ((Nat.card V-1 : ℕ) : ℝ)
        2*(C t-C o)-ν*(ν*wmax-C t) ≤
          ∑ M ∈ ((Finset.univ : Finset (MutationMask m)).filter (fun L : MutationMask m => L.card = 2)),
            (C t-C (selectedAfterMask (edgeSubsetFitness ends w penalty) t M)) := by
  classical
  obtain ⟨wmax,hatt,hmax,_⟩ := edgeSubset_exists_initial_weight_envelope ends hends hnoloop w hw hm
  refine ⟨wmax,hatt,hmax,?_⟩
  intro t o ht ho
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let ν := Nat.card V-1
  let D := (ν : ℝ)*wmax-C t
  let gain := fun M : MutationMask m => C t-C (selectedAfterMask (edgeSubsetFitness ends w penalty) t M)
  let I := {i : Fin m // t i = true ∧ o i = false}
  let S := Finset.univ.filter (fun k : Fin m => t k = true)
  have htcount : oneCount t = ν := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    rw [edgeSubset_edge_card_eq_oneCount ends hends hnoloop] at h
    dsimp only [ν]
    omega
  have hS : S.card = ν := by
    have hc : S.card = oneCount t := by simp only [S,Finset.card_filter,oneCount,bitValue]
    exact hc.trans htcount
  have hCt : (∑ k ∈ S, w k) = C t := by
    dsimp only [S,C]
    rw [Finset.sum_filter]
  have hDsum : (∑ k ∈ S, (wmax-w k)) = D := by
    rw [Finset.sum_sub_distrib,hCt]
    simp only [Finset.sum_const,nsmul_eq_mul,hS]
    rfl
  have hD : 0 ≤ D := by
    rw [← hDsum]
    exact Finset.sum_nonneg (fun k _ => sub_nonneg.mpr (hmax k))
  have hdef (k : Fin m) (hk : t k = true) : wmax-w k ≤ D := by
    rw [← hDsum]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hmax j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  obtain ⟨σ,hσ,_hmask,hpairs⟩ := edgeSubset_tree_exists_injective_pair_exchange
    ends hends hnoloop t o ht ho
  have hex (i : I) : ∃ k : Fin m, t k = true ∧ k ≠ i.val ∧
      (edgeSubsetGraph ends (mutateWithMask t {k,σ i})).IsTree :=
    edgeSubset_tree_second_pair_exchange ends hends hnoloop t ht i.val (σ i)
      i.property.1 (hpairs i).2.1
  choose τ hτt hτne hτtree using hex
  let d := fun a : I × Bool => if a.2 then τ a.1 else a.1.val
  let f := fun a : I × Bool => ({d a,σ a.1} : MutationMask m)
  have hd (a : I × Bool) : t (d a) = true := by
    dsimp only [d]
    cases a.2
    · exact a.1.property.1
    · exact hτt a.1
  have hσfalse (i : I) : t (σ i) = false := (hpairs i).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    have hs : σ a.1 ∈ f b := by
      rw [← hab]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    have hσeq : σ a.1 = σ b.1 := by
      rcases Finset.mem_insert.mp hs with he | he
      · have hh := hd b
        rw [← he,hσfalse] at hh
        contradiction
      · exact Finset.mem_singleton.mp he
    have hi : a.1 = b.1 := hσ hσeq
    have hs' : d a ∈ f b := by rw [← hab]; exact Finset.mem_insert_self _ _
    have hdeq : d a = d b := by
      rcases Finset.mem_insert.mp hs' with he | he
      · exact he
      · have he' := Finset.mem_singleton.mp he
        have hh := hd a
        rw [he',hσfalse] at hh
        contradiction
    apply Prod.ext hi
    rcases a with ⟨i,u⟩
    rcases b with ⟨j,v⟩
    dsimp only at hi
    subst j
    cases u <;> cases v
    · rfl
    · exact False.elim (hτne i (by simpa only [d,Bool.false_eq_true,if_false,if_true] using hdeq.symm))
    · exact False.elim (hτne i (by simpa only [d,Bool.false_eq_true,if_false,if_true] using hdeq))
    · rfl
  let A := (Finset.univ : Finset (MutationMask m)).filter (fun M => M.card = 2)
  have hsub : (Finset.univ : Finset (I × Bool)).image f ⊆ A := by
    intro M hM
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hne : d a ≠ σ a.1 := by
      intro he
      have hh := hd a
      rw [he,hσfalse] at hh
      contradiction
    exact Finset.card_pair hne
  have hgain (M : MutationMask m) : 0 ≤ gain M :=
    sub_nonneg.mpr (edgeSubset_selected_connected_cost_le ends w hw penalty hpenalty t ht.connected M).2
  have hfull : (∑ a : I × Bool, gain (f a)) ≤ ∑ M ∈ A, gain M := by
    calc
      _ = ∑ M ∈ (Finset.univ : Finset (I × Bool)).image f, gain M := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun M _ _ => hgain M)
  have hpoint (i : I) : 2*(w i.val-w (σ i))-D ≤
      gain {τ i,σ i}+gain {i.val,σ i} := by
    have hfirst := tree_pair_selected_gain_ge ends t ht i.val (σ i) i.property.1
      (hσfalse i) (hpairs i).2.2 w penalty
    have hsecond := tree_pair_selected_gain_ge ends t ht (τ i) (σ i) (hτt i)
      (hσfalse i) (hτtree i) w penalty
    have hdeficit := hdef (τ i) (hτt i)
    have hwi := hmax i.val
    change w i.val-w (σ i) ≤ gain {i.val,σ i} at hfirst
    change w (τ i)-w (σ i) ≤ gain {τ i,σ i} at hsecond
    linarith only [hfirst,hsecond,hdeficit,hwi]
  have hsum : 2*(∑ i : I, (w i.val-w (σ i)))-(Fintype.card I : ℝ)*D ≤
      ∑ a : I × Bool, gain (f a) := by
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hpoint i)
    have he : (∑ i : I, (2*(w i.val-w (σ i))-D)) =
        2*(∑ i : I, (w i.val-w (σ i)))-(Fintype.card I : ℝ)*D := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [he] at hs
    have hprod : (∑ a : I × Bool, gain (f a)) =
        ∑ i : I, (gain {τ i,σ i}+gain {i.val,σ i}) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fintype.sum_bool,f,d,if_true,Bool.false_eq_true,if_false]
    rw [hprod]
    exact hs
  have hgap := matched_tree_cost_difference_le t o w hw σ hσ
    (fun i => (hpairs i).1) hσfalse
  change C t-C o ≤ ∑ i : I, (w i.val-w (σ i)) at hgap
  have hI : Fintype.card I ≤ ν := by
    let B := Finset.univ.filter (fun k : Fin m => t k = true ∧ o k = false)
    have hcard : Fintype.card I = B.card := by simp only [I,B,Fintype.card_subtype,Finset.card_filter]
    rw [hcard,← hS]
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1⟩
  have hIR : (Fintype.card I : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hI
  have hmul := mul_le_mul_of_nonneg_right hIR hD
  have hlow : 2*(C t-C o)-(ν : ℝ)*D ≤ ∑ a : I × Bool, gain (f a) := by
    linarith only [hgap,hmul,hsum]
  change 2*(C t-C o)-(ν : ℝ)*D ≤ ∑ M ∈ A, gain M
  exact hlow.trans hfull




/-- Actual pair contribution to the source threshold-log TREE boundary.
The intrinsic optimizer and attained maximum are constructed;positive integer
weights justify the unit-gap threshold.Summed actual pair cost gains give a
quantitative startup surplus.No continuation,drift,return-charge or optimizer
oracle is assumed.This is a pair contribution,not a full drift/runtime bound. -/
theorem edgeSubset_exists_pair_log_surplus
    {V : Type*} [Fintype V] {m : ℕ} (ends : Fin m → V × V)
    (hends : Function.Injective (fun i => s((ends i).1,(ends i).2)))
    (hnoloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : Fin m → ℤ) (hw : ∀ i, 0 < W i)
    (penalty : ℝ) (hpenalty : (∑ i, (W i : ℝ)) < penalty)
    (hambient : (edgeSubsetGraph ends (fun _ => true)).Connected)
    (law : StaticUnaryUnbiasedMutation m) (i j : Fin m) (hij : i ≠ j) :
    let w := fun i => (W i : ℝ)
    let C := fun z : BitString m => ∑ i, if z i then w i else 0
    ∃ o : BitString m, (edgeSubsetGraph ends o).IsTree ∧
      (∀ z, (edgeSubsetGraph ends z).Connected → C o ≤ C z) ∧
      ∃ wmax : ℝ, (∃ i, w i = wmax) ∧ (∀ i, w i ≤ wmax) ∧
        ∀ (k : ℕ) (t : BitString m), (edgeSubsetGraph ends t).IsTree →
          C o+k < C t →
          let ν : ℝ := ((Nat.card V-1 : ℕ) : ℝ)
          let G := C t-C o
          let D := ν*wmax-C t
          let B := fun z : BitString m => if C z ≤ C o+k then 0 else
            1+Real.log ((C z-C o)/((k : ℝ)+1))
          law.weight {i,j}*(2-ν*D/G) ≤
            ∑ M ∈ ((Finset.univ : Finset (MutationMask m)).filter
                (fun L : MutationMask m => L.card = 2)),
              law.weight M*(B t-B (selectedAfterMask (edgeSubsetFitness ends w penalty) t M)) := by
  classical
  let w := fun i => (W i : ℝ)
  let C := fun z : BitString m => ∑ i, if z i then w i else 0
  let fit := edgeSubsetFitness ends w penalty
  have hwR (i : Fin m) : 0 < w i := by
    change (0 : ℝ) < (W i : ℝ)
    exact_mod_cast hw i
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  obtain ⟨o,ho,hopt⟩ := edgeSubset_exists_minimum_connected_tree ends w hwR hambient
  obtain ⟨wmax,hatt,hmax,hcost⟩ := edgeSubset_exists_double_exchange_pair_gain_bound
    ends hends hnoloop hm w (fun i => (hwR i).le) penalty hpenalty
  refine ⟨o,ho,hopt,wmax,hatt,hmax,?_⟩
  intro k t ht hbad
  let ν : ℝ := ((Nat.card V-1 : ℕ) : ℝ)
  let G := fun z : BitString m => C z-C o
  let D := ν*wmax-C t
  let s : ℝ := (k : ℝ)+1
  let f := fun g : ℝ => if g ≤ s then g/s else 1+Real.log (g/s)
  let B := fun z : BitString m => if C z ≤ C o+k then 0 else
    1+Real.log ((C z-C o)/((k : ℝ)+1))
  let next := selectedAfterMask fit t
  let S := (Finset.univ : Finset (MutationMask m)).filter (fun M => M.card = 2)
  have hs : 0 < s := by dsimp only [s]; positivity
  obtain ⟨hfnonneg,_hfmono,hscale⟩ := edgeSubset_thresholdPotential_scalar s hs
  have hfhigh (g : ℝ) (hg : s ≤ g) : f g = 1+Real.log (g/s) := by
    by_cases h : g ≤ s
    · have he : g = s := le_antisymm h hg
      subst g
      simp [f,hs.ne']
    · exact if_neg h
  have hsg : s ≤ G t := integer_edgeCost_gap_ge_succ W t o k
    (by linarith only [hbad])
  have hgpos : 0 < G t := hs.trans_le hsg
  have hBt : B t = f (G t) := by
    rw [show B t = 1+Real.log (G t/s) from if_neg (not_le_of_gt hbad),hfhigh _ hsg]
  have hBle (z : BitString m) (hz : (edgeSubsetGraph ends z).IsTree) :
      B z ≤ f (G z) := by
    change (if C z ≤ C o+k then 0 else 1+Real.log (G z/s)) ≤ f (G z)
    by_cases hb : C z ≤ C o+k
    · rw [if_pos hb]
      exact hfnonneg _ (sub_nonneg.mpr (hopt z hz.connected))
    · rw [if_neg hb,hfhigh _ (integer_edgeCost_gap_ge_succ W z o k
        (by linarith only [lt_of_not_ge hb]))]
  have hpoint (M : MutationMask m) (hM : M ∈ S) :
      C t-C (next M) ≤ G t*(B t-B (next M)) := by
    have hc2 : M.card = 2 := (Finset.mem_filter.mp hM).2
    have hy : (edgeSubsetGraph ends (next M)).IsTree :=
      edgeSubset_selected_tree_of_zero_or_pair ends hends hnoloop w hwR
        penalty hpenalty t ht M (Or.inr hc2)
    have hc := edgeSubset_selected_connected_cost_le ends w (fun i => (hwR i).le)
      penalty hpenalty t ht.connected M
    have h := hscale (G t) (G (next M)) hsg
      (sub_nonneg.mpr (hopt _ hc.1)) (sub_le_sub_right hc.2 _)
    have hclip := hBle (next M) hy
    change G t-G (next M) ≤ G t*(f (G t)-f (G (next M))) at h
    have he : C t-C (next M) = G t-G (next M) := by dsimp only [G]; ring
    rw [hBt,he]
    nlinarith only [h,hclip,hgpos]
  have hsum : (∑ M ∈ S, (C t-C (next M))) ≤
      G t*(∑ M ∈ S, (B t-B (next M))) := by
    calc
      _ ≤ ∑ M ∈ S, G t*(B t-B (next M)) :=
        Finset.sum_le_sum (fun M hM => hpoint M hM)
      _ = _ := by rw [Finset.mul_sum]
  have hA := hcost t o ht ho.connected
  change 2*G t-ν*D ≤ ∑ M ∈ S, (C t-C (next M)) at hA
  have hraw : 2-ν*D/(G t) ≤ ∑ M ∈ S, (B t-B (next M)) := by
    apply (mul_le_mul_iff_right₀ hgpos).mp
    have he : G t*(2-ν*D/(G t)) = 2*G t-ν*D := by
      field_simp [hgpos.ne']
    rw [he]
    exact hA.trans hsum
  let q := law.weight {i,j}
  have hweight (M : MutationMask m) (hM : M ∈ S) : law.weight M = q := by
    apply law.card_invariant
    rw [(Finset.mem_filter.mp hM).2,Finset.card_pair hij]
  have he : q*(∑ M ∈ S, (B t-B (next M))) =
      ∑ M ∈ S, law.weight M*(B t-B (next M)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    rw [hweight M hM]
  change q*(2-ν*D/(G t)) ≤ ∑ M ∈ S, law.weight M*(B t-B (next M))
  exact (mul_le_mul_of_nonneg_left hraw (law.weight_nonneg {i,j})).trans_eq he



end ECRuntime
