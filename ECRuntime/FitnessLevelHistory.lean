import ECRuntime.GenericDriftLowerFiniteHorizonResearch

namespace ECRuntime

open MeasureTheory
open scoped BigOperators MeasureTheory ENNReal Classical NNReal

private noncomputable def reciprocalLevelTail (n : ℕ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico i n, (p j)⁻¹

private theorem reciprocalLevelTail_data (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ i, i < n → 0 < p i) :
    (∀ i, 0 ≤ reciprocalLevelTail n p i ∧ reciprocalLevelTail n p i ≤ reciprocalLevelTail n p 0) ∧
    (∀ i, i ≤ n → (reciprocalLevelTail n p i ≤ 0 ↔ i = n)) ∧
    (∀ i j, i ≤ j → j ≤ n →
      (if i < j then (p i)⁻¹ else 0) ≤ reciprocalLevelTail n p i-reciprocalLevelTail n p j) := by
  have hn (i : ℕ) : 0 ≤ reciprocalLevelTail n p i := by
    exact Finset.sum_nonneg (fun j hj => inv_nonneg.mpr (hp j (Finset.mem_Ico.mp hj).2).le)
  have hb (i : ℕ) : reciprocalLevelTail n p i ≤ reciprocalLevelTail n p 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le j,(Finset.mem_Ico.mp hj).2⟩
    · intro j hj _
      exact inv_nonneg.mpr (hp j (Finset.mem_Ico.mp hj).2).le
  have ht (i : ℕ) (hi : i < n) : (p i)⁻¹ ≤ reciprocalLevelTail n p i := by
    exact Finset.single_le_sum
      (fun j hj => inv_nonneg.mpr (hp j (Finset.mem_Ico.mp hj).2).le)
      (Finset.mem_Ico.mpr ⟨le_rfl,hi⟩)
  refine ⟨fun i => ⟨hn i,hb i⟩,?_,?_⟩
  · intro i hi
    constructor
    · intro hz
      by_contra hne
      have hip : i < n := lt_of_le_of_ne hi hne
      exact (not_le_of_gt (inv_pos.mpr (hp i hip))) ((ht i hip).trans hz)
    · intro he
      subst i
      simp [reciprocalLevelTail]
  · intro i j hij hjn
    have he : reciprocalLevelTail n p i-reciprocalLevelTail n p j =
        ∑ k ∈ Finset.Ico i j, (p k)⁻¹ := by
      simp only [reciprocalLevelTail]
      rw [Finset.sum_Ico_eq_sub _ (hij.trans hjn),Finset.sum_Ico_eq_sub _ hjn,
        Finset.sum_Ico_eq_sub _ hij]
      ring
    rw [he]
    by_cases hlt : i < j
    · rw [if_pos hlt]
      exact Finset.single_le_sum
        (fun k hk => inv_nonneg.mpr (hp k ((Finset.mem_Ico.mp hk).2.trans_le hjn)).le)
        (Finset.mem_Ico.mpr ⟨le_rfl,hlt⟩)
    · rw [if_neg hlt]
      exact Finset.sum_nonneg (fun k hk => inv_nonneg.mpr (hp k ((Finset.mem_Ico.mp hk).2.trans_le hjn)).le)


private theorem finiteLevelPotential_initialMean
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (G : ℕ → ℝ) (hn : G n = 0)
    (L : Ω → ℕ) (hL : Measurable L) (hbound : ∀ ω, L ω ≤ n) :
    (∫⁻ ω, ENNReal.ofReal (G (L ω)) ∂μ) =
      ∑ i ∈ Finset.range n, μ {ω | L ω = i}*ENNReal.ofReal (G i) := by
  classical
  have hfib (i : ℕ) : MeasurableSet {ω | L ω = i} := hL (measurableSet_singleton i)
  let J : ℕ → Ω → ℝ≥0∞ := fun i => {ω | L ω = i}.indicator (fun _ => ENNReal.ofReal (G i))
  have hsplit : (fun ω => ENNReal.ofReal (G (L ω))) =
      fun ω => ∑ i ∈ Finset.range (n+1), J i ω := by
    funext ω
    rw [Finset.sum_eq_single (L ω)]
    · simp [J]
    · intro j _ hne
      simp [J,Ne.symm hne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound ω))))
  have hmean : (∫⁻ ω, ENNReal.ofReal (G (L ω)) ∂μ) =
      ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (G i)*μ {ω | L ω = i} := by
    rw [hsplit,lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hfib i))]
    apply Finset.sum_congr rfl
    intro i _
    exact lintegral_indicator_const (hfib i) _
  rw [Finset.sum_range_succ,hn] at hmean
  simp only [ENNReal.ofReal_zero,zero_mul,add_zero] at hmean
  have he : (∫⁻ ω, ENNReal.ofReal (G (L ω)) ∂μ) =
      ∑ i ∈ Finset.range n, μ {ω | L ω = i}*ENNReal.ofReal (G i) := by
    simpa only [mul_comm] using hmean
  exact he

private theorem reciprocalLevelTail_initialMean
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, i < n → 0 < p i)
    (L : Ω → ℕ) (hL : Measurable L) (hbound : ∀ ω, L ω ≤ n) :
    let R := reciprocalLevelTail n p
    (∫⁻ ω, ENNReal.ofReal (R (L ω)) ∂μ) =
      (∑ i ∈ Finset.range n, μ {ω | L ω = i}*ENNReal.ofReal (R i)) ∧
      (∑ i ∈ Finset.range n, μ {ω | L ω = i}*ENNReal.ofReal (R i)) ≤ ENNReal.ofReal (R 0) := by
  classical
  let R := reciprocalLevelTail n p
  have he := finiteLevelPotential_initialMean μ n R (by simp [R,reciprocalLevelTail]) L hL hbound
  refine ⟨he,?_⟩
  rw [← he]
  calc
    (∫⁻ ω, ENNReal.ofReal (R (L ω)) ∂μ) ≤ ∫⁻ _ω, ENNReal.ofReal (R 0) ∂μ :=
      lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal ((reciprocalLevelTail_data n p hp).1 (L ω)).2)
    _ = ENNReal.ofReal (R 0) := by simp

/-- Corrected P07 T1 for actual history-adapted elitist finite levels.
Conditional progress probabilities derive reciprocal-potential drift;finite
runtime and the initialization-weighted mean bound are conclusions. -/
theorem adapted_fitnessLevels_conditionalRuntime_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, i < n → 0 < p i)
    (L : ℕ → Ω → ℕ) (hL : StronglyAdapted F L)
    (hbound : ∀ t ω, L t ω ≤ n)
    (helite : ∀ t, ∀ᵐ ω ∂μ, L t ω ≤ L (t+1) ω)
    (hprogress : ∀ t, ∀ᵐ ω ∂μ, L t ω < n →
      p (L t ω) ≤ μ[fun ω => if L t ω < L (t+1) ω then (1 : ℝ) else 0 | F t] ω) :
    let R := fun i : ℕ => ∑ j ∈ Finset.Ico i n, (p j)⁻¹
    let T := hittingAfter L {n} 0
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ R (L 0 ω)) ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤
        ∑ i ∈ Finset.range n, μ {ω | L 0 ω = i} * ENNReal.ofReal (R i) := by
  classical
  let R := reciprocalLevelTail n p
  let C := R 0
  let V : ℕ → Ω → ℝ := fun t ω => R (L t ω)
  let T := hittingAfter L {n} 0
  obtain ⟨hRb,hRzero,hRdrop⟩ := reciprocalLevelTail_data n p hp
  have hC : 0 ≤ C := (hRb 0).1
  have hRcont : Continuous R := continuous_of_discreteTopology
  have hV : StronglyAdapted F V := fun t => hRcont.comp_stronglyMeasurable (hL t)
  have hLm (t : ℕ) : Measurable (L t) := (hL t).measurable.mono (F.le t) le_rfl
  have hIntBound (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C) :
      Integrable f μ := by
    apply (integrable_const C).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]
      exact (hb ω).2)
  have hVInt (t : ℕ) : Integrable (V t) μ :=
    hIntBound _ ((hV t).measurable.mono (F.le t) le_rfl) (fun ω => hRb (L t ω))
  have hclock : hittingAfter V (Set.Iic (0 : ℝ)) 0 = T := by
    funext ω
    have he (t : ℕ) : V t ω ≤ 0 ↔ L t ω = n := hRzero _ (hbound t ω)
    simp only [hittingAfter,Set.mem_Iic,Set.mem_singleton_iff,he,T]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter V (Set.Iic (0 : ℝ)) 0 ω →
        (1 : ℝ) ≤ V t ω-μ[V (t+1) | F t] ω := by
    intro t
    let A : Ω → ℝ := fun ω => if L t ω < n then (p (L t ω))⁻¹ else 0
    let B : Ω → ℝ := fun ω => if L t ω < L (t+1) ω then 1 else 0
    have hAc : Continuous (fun i : ℕ => if i < n then (p i)⁻¹ else 0) := continuous_of_discreteTopology
    have hA : StronglyMeasurable[F t] A := hAc.comp_stronglyMeasurable (hL t)
    have hAb (ω : Ω) : 0 ≤ A ω ∧ A ω ≤ C := by
      by_cases hi : L t ω < n
      · have hs : (p (L t ω))⁻¹ ≤ R (L t ω) :=
          Finset.single_le_sum
            (fun j hj => inv_nonneg.mpr (hp j (Finset.mem_Ico.mp hj).2).le)
            (Finset.mem_Ico.mpr ⟨le_rfl,hi⟩)
        exact ⟨by simpa only [A,if_pos hi] using (inv_pos.mpr (hp _ hi)).le,
          by simpa only [A,if_pos hi] using hs.trans (hRb _).2⟩
      · simpa only [A,if_neg hi] using (show 0 ≤ (0 : ℝ) ∧ 0 ≤ C from ⟨le_rfl,hC⟩)
    have hBm : Measurable B :=
      measurable_const.piecewise (measurableSet_lt (hLm t) (hLm (t+1))) measurable_const
    have hBInt : Integrable B μ := by
      apply (integrable_const (1 : ℝ)).mono' hBm.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun ω => by
        dsimp only [B]
        split_ifs <;> norm_num)
    have hABInt : Integrable (fun ω => A ω*B ω) μ := by
      apply hIntBound _ (((hA.measurable.mono (F.le t) le_rfl).mul hBm))
      intro ω
      change 0 ≤ A ω*B ω ∧ A ω*B ω ≤ C
      by_cases hi : L t ω < L (t+1) ω
      · simpa only [B,if_pos hi,mul_one] using hAb ω
      · simp only [B,if_neg hi,mul_zero]
        exact ⟨le_rfl,hC⟩
    have hpoint : ∀ᵐ ω ∂μ, A ω*B ω ≤ V t ω-V (t+1) ω := by
      filter_upwards [helite t] with ω hm
      have hd := hRdrop (L t ω) (L (t+1) ω) hm (hbound (t+1) ω)
      by_cases hi : L t ω < L (t+1) ω
      · have hin : L t ω < n := hi.trans_le (hbound (t+1) ω)
        simpa only [A,B,V,if_pos hi,if_pos hin,mul_one] using hd
      · simpa only [B,if_neg hi,mul_zero,V] using hd
    have hce := condExp_mono (m := F t) hABInt ((hVInt t).sub (hVInt (t+1))) hpoint
    have hpull := condExp_mul_of_stronglyMeasurable_left hA hABInt hBInt
    have hsub := condExp_sub (hVInt t) (hVInt (t+1)) (F t)
    rw [condExp_of_stronglyMeasurable (F.le t) (hV t) (hVInt t)] at hsub
    filter_upwards [hce,hpull,hsub,hprogress t] with ω hc hpu hs hpr ht
    rw [hclock] at ht
    have hne : L t ω ≠ n := notMem_of_lt_hittingAfter ht (Nat.zero_le t)
    have hi : L t ω < n := lt_of_le_of_ne (hbound t ω) hne
    change μ[fun ω => A ω*B ω | F t] ω ≤ μ[fun ω => V t ω-V (t+1) ω | F t] ω at hc
    change μ[fun ω => A ω*B ω | F t] ω = A ω*μ[B | F t] ω at hpu
    change μ[fun ω => V t ω-V (t+1) ω | F t] ω = V t ω-μ[V (t+1) | F t] ω at hs
    rw [hpu,hs] at hc
    dsimp only [A] at hc
    rw [if_pos hi] at hc
    calc
      1 = (p (L t ω))⁻¹*p (L t ω) := (inv_mul_cancel₀ (hp _ hi).ne').symm
      _ ≤ (p (L t ω))⁻¹*μ[B | F t] ω :=
        mul_le_mul_of_nonneg_left (hpr hi) (inv_nonneg.mpr (hp _ hi).le)
      _ ≤ V t ω-μ[V (t+1) | F t] ω := hc
  have hterminal : (fun ω => if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) = fun _ => (0 : ℝ) := by
    funext ω
    by_cases ht : hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤
    · rw [if_pos ht]
    · rw [if_neg ht]
      have hz : V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω ≤ 0 :=
        hittingAfter_mem_set_of_ne_top ht
      exact le_antisymm hz (hRb _).1
  have htInt : Integrable (fun ω => if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) μ := by
    rw [hterminal]
    exact integrable_const _
  have ho := adapted_firstHit_conditionalRuntime_le_residual μ F V hV hVInt 0 1 (by norm_num) hstep htInt
  dsimp only at ho ⊢
  rw [hterminal,condExp_const (F.le 0),hclock] at ho
  simp only [sub_zero,div_one] at ho
  refine ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,?_⟩
  have he := adapted_firstHit_conditionalRuntime_le_extendedBudget μ F V hV hVInt 0 1 (by norm_num) hstep
  dsimp only at he
  have hbudget : (fun ω => ENNReal.ofReal (V 0 ω-
      (if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
        else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω))) =
      fun ω => ENNReal.ofReal (V 0 ω) := by
    funext ω
    have hz := congrFun hterminal ω
    change (if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) = 0 at hz
    rw [hz,sub_zero]
  rw [hbudget,hclock] at he
  simp only [ENNReal.ofReal_one,one_mul] at he
  have hi := lintegral_mono_ae he
  rw [lintegral_condLExp (F.le 0),lintegral_condLExp (F.le 0)] at hi
  change (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (R (L 0 ω)) ∂μ at hi
  exact hi.trans_eq (reciprocalLevelTail_initialMean μ n p hp (L 0) (hLm 0) (hbound 0)).1


/-- The explicit final inequality of corrected P07 T1:initial-level averaging
is bounded by the complete reciprocal sum,with optimal starts contributing zero. -/
theorem fitnessLevels_initialMean_le_total
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, i < n → 0 < p i)
    (L : Ω → ℕ) (hL : Measurable L) (hbound : ∀ ω, L ω ≤ n) :
    let R := fun i : ℕ => ∑ j ∈ Finset.Ico i n, (p j)⁻¹
    (∑ i ∈ Finset.range n, μ {ω | L ω = i}*ENNReal.ofReal (R i)) ≤ ENNReal.ofReal (R 0) := by
  exact (reciprocalLevelTail_initialMean μ n p hp L hL hbound).2


private theorem refinedLevel_weightedGap_identity
    (n i : ℕ) (hi : i < n) (a : ℕ → ℝ) (ha : a n = 0)
    (χ : ℝ) (γ : ℕ → ℝ)
    (hnorm : ∑ j ∈ Finset.Ico (i+1) (n+1), γ j = 1) :
    let G := fun k : ℕ => a k+χ*∑ l ∈ Finset.Ico (k+1) n, a l
    (∑ j ∈ Finset.Ico (i+1) (n+1), γ j*(G i-G j)) =
      a i+∑ k ∈ Finset.Ico (i+1) n,
        a k*(χ*(∑ j ∈ Finset.Ico k (n+1), γ j)-γ k) := by
  classical
  let G := fun k : ℕ => a k+χ*∑ l ∈ Finset.Ico (k+1) n, a l
  have hGn : G n = 0 := by simp [G,ha]
  have htri : (∑ j ∈ Finset.Ico (i+1) n, γ j*(∑ k ∈ Finset.Ico (j+1) n, a k)) =
      ∑ k ∈ Finset.Ico (i+1) n, a k*(∑ j ∈ Finset.Ico (i+1) k, γ j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_Ico_Ico_comm' (i+1) n (fun j k => γ j*a k)]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hmean : (∑ j ∈ Finset.Ico (i+1) (n+1), γ j*G j) =
      (∑ j ∈ Finset.Ico (i+1) n, γ j*a j)+
        χ*(∑ k ∈ Finset.Ico (i+1) n, a k*(∑ j ∈ Finset.Ico (i+1) k, γ j)) := by
    calc
      (∑ j ∈ Finset.Ico (i+1) (n+1), γ j*G j) =
          ∑ j ∈ Finset.Ico (i+1) n, γ j*G j := by
        rw [Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hi)]
        simp only [hGn,mul_zero,add_zero]
      _ = (∑ j ∈ Finset.Ico (i+1) n, γ j*a j)+
          χ*(∑ j ∈ Finset.Ico (i+1) n, γ j*(∑ k ∈ Finset.Ico (j+1) n, a k)) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [G]
        ring
      _ = _ := by rw [htri]
  have hprefix (k : ℕ) (hk : k ∈ Finset.Ico (i+1) n) :
      (∑ j ∈ Finset.Ico (i+1) k, γ j) = 1-∑ j ∈ Finset.Ico k (n+1), γ j := by
    have hh := Finset.sum_Ico_consecutive γ (Finset.mem_Ico.mp hk).1
      (Nat.le_succ_of_le (Finset.mem_Ico.mp hk).2.le)
    rw [hnorm] at hh
    linarith only [hh]
  have hlin : χ*(∑ k ∈ Finset.Ico (i+1) n, a k)-
      (∑ k ∈ Finset.Ico (i+1) n, γ k*a k)-
      χ*(∑ k ∈ Finset.Ico (i+1) n, a k*(∑ j ∈ Finset.Ico (i+1) k, γ j)) =
      ∑ k ∈ Finset.Ico (i+1) n,
        (χ*a k-γ k*a k-χ*(a k*(∑ j ∈ Finset.Ico (i+1) k, γ j))) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have hcorr : (∑ k ∈ Finset.Ico (i+1) n,
      a k*(χ*(∑ j ∈ Finset.Ico k (n+1), γ j)-γ k)) =
      χ*(∑ k ∈ Finset.Ico (i+1) n, a k)-
      (∑ k ∈ Finset.Ico (i+1) n, γ k*a k)-
      χ*(∑ k ∈ Finset.Ico (i+1) n, a k*(∑ j ∈ Finset.Ico (i+1) k, γ j)) := by
    rw [hlin]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hprefix k hk]
    ring
  calc
    (∑ j ∈ Finset.Ico (i+1) (n+1), γ j*(G i-G j)) =
        (∑ j ∈ Finset.Ico (i+1) (n+1), γ j)*G i-
          ∑ j ∈ Finset.Ico (i+1) (n+1), γ j*G j := by
      rw [Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = G i-((∑ j ∈ Finset.Ico (i+1) n, γ j*a j)+
        χ*(∑ k ∈ Finset.Ico (i+1) n, a k*(∑ j ∈ Finset.Ico (i+1) k, γ j))) := by
      rw [hnorm,one_mul,hmean]
    _ = _ := by
      rw [hcorr]
      dsimp only [G]
      ring

private theorem refinedLevel_potential_data
    (n : ℕ) (s : ℕ → ℝ) (hs : ∀ i, i < n → 0 < s i)
    (χ : ℝ) (hχ : 0 ≤ χ)
    (hadj : ∀ i, i+1 < n → (1-χ)*s i ≤ s (i+1)) :
    let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
    let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
    Antitone G ∧ (∀ i, 0 ≤ G i ∧ G i ≤ G 0 ∧ (G i = 0 ↔ n ≤ i)) := by
  classical
  let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
  let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
  have ha (i : ℕ) : 0 ≤ a i := by
    by_cases hi : i < n
    · simpa only [a,if_pos hi] using inv_nonneg.mpr (hs i hi).le
    · simp only [a,if_neg hi,le_refl]
  have htail (i : ℕ) : 0 ≤ χ*∑ k ∈ Finset.Ico (i+1) n, a k :=
    mul_nonneg hχ (Finset.sum_nonneg (fun k _ => ha k))
  have hGnonneg (i : ℕ) : 0 ≤ G i := add_nonneg (ha i) (htail i)
  have hGzero (i : ℕ) (hi : n ≤ i) : G i = 0 := by
    dsimp only [G,a]
    rw [if_neg (not_lt_of_ge hi),Finset.Ico_eq_empty_of_le (by omega : n ≤ i+1)]
    simp only [Finset.sum_empty,mul_zero,add_zero]
  have hdiff (i : ℕ) (hi : i+1 < n) : G i-G (i+1) = a i-(1-χ)*a (i+1) := by
    dsimp only [G]
    rw [Finset.sum_eq_sum_Ico_succ_bot hi a]
    ring
  have hanti : Antitone G := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i+1 < n
    · have hip : i < n := (Nat.lt_succ_self i).trans hi
      have hrec : (1-χ)*a (i+1) ≤ a i := by
        dsimp only [a]
        rw [if_pos hi,if_pos hip]
        have hh : (1-χ)/s (i+1) ≤ 1/s i :=
          (div_le_div_iff₀ (hs (i+1) hi) (hs i hip)).mpr (by simpa only [one_mul] using hadj i hi)
        simpa only [div_eq_mul_inv,one_mul] using hh
      have hd := hdiff i hi
      linarith only [hd,hrec]
    · rw [hGzero (i+1) (le_of_not_gt hi)]
      exact hGnonneg i
  refine ⟨hanti,?_⟩
  intro i
  refine ⟨hGnonneg i,hanti (Nat.zero_le i),?_⟩
  constructor
  · intro hz
    change G i = 0 at hz
    by_contra hn
    have hi : i < n := lt_of_not_ge hn
    have hp : 0 < a i := by simpa only [a,if_pos hi] using inv_pos.mpr (hs i hi)
    have hle : a i ≤ G i := le_add_of_nonneg_right (htail i)
    rw [hz] at hle
    exact (not_le_of_gt hp) hle
  · exact hGzero i


/-- The scalar critical dependency of P07 T3:the refined potential is bounded
and antitone,and actual forward lower bounds imply unit weighted decrease.
Nonterminal upper viscosity is kept exactly as in the source. -/
theorem refinedFitnessLevels_potential_certificate
    (n : ℕ) (s : ℕ → ℝ) (hs : ∀ i, i < n → 0 < s i)
    (χ : ℝ) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hadj : ∀ i, i+1 < n → (1-χ)*s i ≤ s (i+1))
    (γ : ℕ → ℕ → ℝ)
    (hnorm : ∀ i, i < n → ∑ j ∈ Finset.Ico (i+1) (n+1), γ i j = 1)
    (hvisc : ∀ i j, i < j → j < n →
      γ i j ≤ χ * ∑ k ∈ Finset.Ico j (n+1), γ i k) :
    let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
    let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
    Antitone G ∧
      (∀ i, 0 ≤ G i ∧ G i ≤ G 0 ∧ (G i = 0 ↔ n ≤ i)) ∧
      ∀ i, i < n → ∀ q : ℕ → ℝ,
        (∀ j, i < j → j ≤ n → s i*γ i j ≤ q j) →
          1 ≤ ∑ j ∈ Finset.Ico (i+1) (n+1), q j*(G i-G j) := by
  classical
  let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
  let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
  obtain ⟨hanti,hdata⟩ := refinedLevel_potential_data n s hs χ hχ.1 hadj
  refine ⟨hanti,hdata,?_⟩
  intro i hi q hq
  have han : a n = 0 := by simp only [a,lt_self_iff_false,if_false]
  have hid := refinedLevel_weightedGap_identity n i hi a han χ (γ i) (hnorm i hi)
  have hgamma : (s i)⁻¹ ≤ ∑ j ∈ Finset.Ico (i+1) (n+1), γ i j*(G i-G j) := by
    rw [hid]
    have hc : 0 ≤ ∑ k ∈ Finset.Ico (i+1) n,
        a k*(χ*(∑ j ∈ Finset.Ico k (n+1), γ i j)-γ i k) := by
      apply Finset.sum_nonneg
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hak : 0 ≤ a k := by simpa only [a,if_pos hk'.2] using (inv_pos.mpr (hs k hk'.2)).le
      exact mul_nonneg hak (sub_nonneg.mpr (hvisc i k (by omega) hk'.2))
    simpa only [a,if_pos hi] using le_add_of_nonneg_right hc
  have hcomp : s i*(∑ j ∈ Finset.Ico (i+1) (n+1), γ i j*(G i-G j)) ≤
      ∑ j ∈ Finset.Ico (i+1) (n+1), q j*(G i-G j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hgap : 0 ≤ G i-G j := sub_nonneg.mpr (hanti (by omega))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hq j (by omega) (by omega)) hgap
  calc
    1 = s i*(s i)⁻¹ := (mul_inv_cancel₀ (hs i hi).ne').symm
    _ ≤ s i*(∑ j ∈ Finset.Ico (i+1) (n+1), γ i j*(G i-G j)) :=
      mul_le_mul_of_nonneg_left hgamma (hs i hi).le
    _ ≤ _ := hcomp


/-- Corrected P07 T3 for actual history-adapted elitist finite levels.
Actual conditional next-level indicators derive refined-potential drift;
finite runtime and initialization averaging are conclusions. -/
theorem adapted_refinedFitnessLevels_conditionalRuntime_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (n : ℕ) (s : ℕ → ℝ) (hs : ∀ i, i < n → 0 < s i)
    (χ : ℝ) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hadj : ∀ i, i+1 < n → (1-χ)*s i ≤ s (i+1))
    (γ : ℕ → ℕ → ℝ)
    (hnorm : ∀ i, i < n → ∑ j ∈ Finset.Ico (i+1) (n+1), γ i j = 1)
    (hvisc : ∀ i j, i < j → j < n →
      γ i j ≤ χ*∑ k ∈ Finset.Ico j (n+1), γ i k)
    (L : ℕ → Ω → ℕ) (hL : StronglyAdapted F L)
    (hbound : ∀ t ω, L t ω ≤ n)
    (helite : ∀ t, ∀ᵐ ω ∂μ, L t ω ≤ L (t+1) ω)
    (htrans : ∀ t, ∀ᵐ ω ∂μ, ∀ j, L t ω < j → j ≤ n →
      s (L t ω)*γ (L t ω) j ≤
        μ[fun ω => if L (t+1) ω = j then (1 : ℝ) else 0 | F t] ω) :
    let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
    let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
    let T := hittingAfter L {n} 0
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      (∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ G (L 0 ω)) ∧
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤
        ∑ i ∈ Finset.range n, μ {ω | L 0 ω = i}*ENNReal.ofReal (G i) := by
  classical
  let a := fun k : ℕ => if k < n then (s k)⁻¹ else 0
  let G := fun i : ℕ => a i+χ*∑ k ∈ Finset.Ico (i+1) n, a k
  let C := G 0
  let V : ℕ → Ω → ℝ := fun t ω => G (L t ω)
  let T := hittingAfter L {n} 0
  obtain ⟨hanti,hdata,hrow⟩ := refinedFitnessLevels_potential_certificate n s hs χ hχ hadj γ hnorm hvisc
  have hC : 0 ≤ C := (hdata 0).1
  have hGcont : Continuous G := continuous_of_discreteTopology
  have hV : StronglyAdapted F V := fun t => hGcont.comp_stronglyMeasurable (hL t)
  have hLm (t : ℕ) : Measurable (L t) := (hL t).measurable.mono (F.le t) le_rfl
  have hIntBound (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C) :
      Integrable f μ := by
    apply (integrable_const C).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]
      exact (hb ω).2)
  have hVInt (t : ℕ) : Integrable (V t) μ :=
    hIntBound _ ((hV t).measurable.mono (F.le t) le_rfl)
      (fun ω => ⟨(hdata (L t ω)).1,(hdata (L t ω)).2.1⟩)
  have hGn : G n = 0 := (hdata n).2.2.mpr le_rfl
  have hclock : hittingAfter V (Set.Iic (0 : ℝ)) 0 = T := by
    funext ω
    have he (t : ℕ) : V t ω ≤ 0 ↔ L t ω = n := by
      constructor
      · intro hv
        have hz : G (L t ω) = 0 := le_antisymm hv (hdata (L t ω)).1
        exact le_antisymm (hbound t ω) ((hdata (L t ω)).2.2.mp hz)
      · intro hx
        change G (L t ω) ≤ 0
        rw [hx,hGn]
    simp only [hittingAfter,Set.mem_Iic,Set.mem_singleton_iff,he,T]
  have hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter V (Set.Iic (0 : ℝ)) 0 ω →
        (1 : ℝ) ≤ V t ω-μ[V (t+1) | F t] ω := by
    intro t
    let A : ℕ → Ω → ℝ := fun j ω => if L t ω < j then G (L t ω)-G j else 0
    let B : ℕ → Ω → ℝ := fun j ω => if L (t+1) ω = j then 1 else 0
    have hA (j : ℕ) : StronglyMeasurable[F t] (A j) := by
      have hc : Continuous (fun i : ℕ => if i < j then G i-G j else 0) := continuous_of_discreteTopology
      exact hc.comp_stronglyMeasurable (hL t)
    have hAb (j : ℕ) (ω : Ω) : 0 ≤ A j ω ∧ A j ω ≤ C := by
      by_cases hi : L t ω < j
      · have hg : 0 ≤ G (L t ω)-G j := sub_nonneg.mpr (hanti hi.le)
        have hb : G (L t ω)-G j ≤ C :=
          (sub_le_self _ (hdata j).1).trans (hdata (L t ω)).2.1
        exact ⟨by simpa only [A,if_pos hi] using hg,by simpa only [A,if_pos hi] using hb⟩
      · simpa only [A,if_neg hi] using (show 0 ≤ (0 : ℝ) ∧ 0 ≤ C from ⟨le_rfl,hC⟩)
    have hBm (j : ℕ) : Measurable (B j) :=
      measurable_const.piecewise ((hLm (t+1)) (measurableSet_singleton j)) measurable_const
    have hBInt (j : ℕ) : Integrable (B j) μ := by
      apply (integrable_const (1 : ℝ)).mono' (hBm j).aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun ω => by dsimp only [B]; split_ifs <;> norm_num)
    have hABInt (j : ℕ) : Integrable (fun ω => A j ω*B j ω) μ := by
      apply hIntBound _ (((hA j).measurable.mono (F.le t) le_rfl).mul (hBm j))
      intro ω
      change 0 ≤ A j ω*B j ω ∧ A j ω*B j ω ≤ C
      by_cases hi : L (t+1) ω = j
      · simpa only [B,if_pos hi,mul_one] using hAb j ω
      · simp only [B,if_neg hi,mul_zero]
        exact ⟨le_rfl,hC⟩
    have hpoint : (fun ω => V t ω-V (t+1) ω) =ᵐ[μ]
        fun ω => ∑ j ∈ Finset.range (n+1), A j ω*B j ω := by
      filter_upwards [helite t] with ω hm
      rw [Finset.sum_eq_single (L (t+1) ω)]
      · by_cases hi : L t ω < L (t+1) ω
        · simp [A,B,hi,V]
        · have he : L t ω = L (t+1) ω := le_antisymm hm (le_of_not_gt hi)
          simp [A,B,he,V]
      · intro j _ hj
        simp only [B,if_neg (Ne.symm hj),mul_zero]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound (t+1) ω))))
    have hsumfun : (∑ j ∈ Finset.range (n+1), fun ω => A j ω*B j ω) =
        fun ω => ∑ j ∈ Finset.range (n+1), A j ω*B j ω := by
      funext ω
      simp only [Finset.sum_apply]
    have hcs := condExp_finsetSum (μ := μ) (s := Finset.range (n+1))
      (f := fun j ω => A j ω*B j ω) (fun j _ => hABInt j) (F t)
    rw [hsumfun] at hcs
    have hce := condExp_congr_ae (m := F t) hpoint
    have hpull : ∀ᵐ ω ∂μ, ∀ j,
        μ[fun ω => A j ω*B j ω | F t] ω = A j ω*μ[B j | F t] ω := by
      apply ae_all_iff.2
      intro j
      exact condExp_mul_of_stronglyMeasurable_left (hA j) (hABInt j) (hBInt j)
    have hsub := condExp_sub (hVInt t) (hVInt (t+1)) (F t)
    rw [condExp_of_stronglyMeasurable (F.le t) (hV t) (hVInt t)] at hsub
    filter_upwards [hce,hcs,hpull,hsub,htrans t] with ω he hc hpu hz htr ht
    simp only [Finset.sum_apply] at hc
    change μ[fun ω => V t ω-V (t+1) ω | F t] ω = V t ω-μ[V (t+1) | F t] ω at hz
    have hinc : V t ω-μ[V (t+1) | F t] ω =
        ∑ j ∈ Finset.range (n+1), A j ω*μ[B j | F t] ω := by
      rw [← hz,he,hc]
      apply Finset.sum_congr rfl
      intro j _
      exact hpu j
    have hrestrict : (∑ j ∈ Finset.range (n+1), A j ω*μ[B j | F t] ω) =
        ∑ j ∈ Finset.Ico (L t ω+1) (n+1), μ[B j | F t] ω*(G (L t ω)-G j) := by
      have hif (j : ℕ) : A j ω*μ[B j | F t] ω =
          if L t ω < j then μ[B j | F t] ω*(G (L t ω)-G j) else 0 := by
        by_cases hj : L t ω < j <;> simp [A,hj,mul_comm]
      simp_rw [hif]
      rw [← Finset.sum_filter]
      have hset : (Finset.range (n+1)).filter (fun j => L t ω < j) =
          Finset.Ico (L t ω+1) (n+1) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
        omega
      rw [hset]
    rw [hclock] at ht
    have hne : L t ω ≠ n := notMem_of_lt_hittingAfter ht (Nat.zero_le t)
    have hi : L t ω < n := lt_of_le_of_ne (hbound t ω) hne
    rw [hinc,hrestrict]
    exact hrow (L t ω) hi (fun j => μ[B j | F t] ω) htr
  have hterminal : (fun ω => if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) = fun _ => (0 : ℝ) := by
    funext ω
    by_cases ht : hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤
    · rw [if_pos ht]
    · rw [if_neg ht]
      have hz : V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω ≤ 0 :=
        hittingAfter_mem_set_of_ne_top ht
      exact le_antisymm hz (hdata _).1
  have htInt : Integrable (fun ω => if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) μ := by
    rw [hterminal]
    exact integrable_const _
  have ho := adapted_firstHit_conditionalRuntime_le_residual μ F V hV hVInt 0 1 (by norm_num) hstep htInt
  dsimp only at ho ⊢
  rw [hterminal,condExp_const (F.le 0),hclock] at ho
  simp only [sub_zero,div_one] at ho
  refine ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,?_⟩
  have he := adapted_firstHit_conditionalRuntime_le_extendedBudget μ F V hV hVInt 0 1 (by norm_num) hstep
  dsimp only at he
  have hbudget : (fun ω => ENNReal.ofReal (V 0 ω-
      (if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
        else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω))) =
      fun ω => ENNReal.ofReal (V 0 ω) := by
    funext ω
    have hz := congrFun hterminal ω
    change (if hittingAfter V (Set.Iic (0 : ℝ)) 0 ω = ⊤ then 0
      else V (hittingAfter V (Set.Iic (0 : ℝ)) 0 ω).untopA ω) = 0 at hz
    rw [hz,sub_zero]
  rw [hbudget,hclock] at he
  simp only [ENNReal.ofReal_one,one_mul] at he
  have hi := lintegral_mono_ae he
  rw [lintegral_condLExp (F.le 0),lintegral_condLExp (F.le 0)] at hi
  change (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (G (L 0 ω)) ∂μ at hi
  exact hi.trans_eq (finiteLevelPotential_initialMean μ n G hGn (L 0) (hLm 0) (hbound 0))

end ECRuntime
