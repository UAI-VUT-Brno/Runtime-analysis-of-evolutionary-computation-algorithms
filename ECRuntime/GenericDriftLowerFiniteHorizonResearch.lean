import ECRuntime.AdditiveDrift
import ECRuntime.HittingTime
import Mathlib

namespace ECRuntime

/-! P07 general additive-drift lower bound frontier. Finite-horizon
stopping-time bounds require a residual-potential term; directly
reversing the existing upper-drift Bellman certificate is invalid. -/

/-- Residual potential after a finite number of transitions, frozen at
first entry to the target. This is a finite recursive expectation. -/
noncomputable def finiteStoppedPotential {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (target : Set α)
    [DecidablePred (fun y : α => y ∈ target)]
    (potential : α → Real) : Nat → α → Real
  | 0, y => potential y
  | t + 1, y =>
      if y ∈ target then potential y
      else ∑ z : α, P y z * finiteStoppedPotential P target potential t z

/-- Explicit finite-horizon drift inequality with the nonnegative residual
potential retained. This is the finite stopped-process ingredient of
Stage 352, and does not assume a zero residual at a finite horizon. -/
theorem proposed_genericDriftLower_finiteHorizon_withResidual
    {α : Type*} [Fintype α]
    (P : TransitionMatrix α) (hP : IsStochastic P)
    (target : Set α) [DecidablePred (fun y : α => y ∈ target)]
    (potential : α → Real)
    (hpot : ∀ y, 0 ≤ potential y)
    (hzero : ∀ y ∈ target, potential y = 0)
    (δ : Real) (hδ : 0 < δ)
    (hstep : ∀ y ∉ target,
      (∑ z : α, P y z * (potential y - potential z)) ≤ δ)
    (x : α) (t : Nat) :
    potential x ≤ δ * finiteHorizonRuntime P target t x +
      finiteStoppedPotential P target potential t x := by
  classical
  -- The finite-horizon inequality does not need a positive lower bound on
  -- the residual: it is deliberately retained on the right-hand side.
  have hdiff (y : α) :
      (∑ z : α, P y z * (potential y - potential z)) =
        potential y - expectedValueAfter P potential y := by
    calc
      (∑ z : α, P y z * (potential y - potential z)) =
          (∑ z : α, P y z * potential y) -
            (∑ z : α, P y z * potential z) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro z hz
          ring
      _ = potential y - expectedValueAfter P potential y := by
          rw [← Finset.sum_mul, hP.2 y, one_mul]
          rfl
  induction t generalizing x with
  | zero =>
      have hstart_nonneg : 0 ≤ potential x := hpot x
      have hdelta_nonneg : 0 ≤ δ := hδ.le
      have _ : 0 ≤ potential x + δ := add_nonneg hstart_nonneg hdelta_nonneg
      simp [finiteHorizonRuntime, finiteStoppedPotential]
  | succ t ih =>
      by_cases hx : x ∈ target
      · simp [finiteStoppedPotential, hx, hzero x hx]
      · have hd : potential x ≤ δ + expectedValueAfter P potential x := by
          have h := hstep x hx
          rw [hdiff x] at h
          linarith
        have hrec : ∀ z : α,
            potential z ≤ δ * finiteHorizonRuntime P target t z +
              finiteStoppedPotential P target potential t z := ih
        have hev := expectedValueAfter_mono P hP potential
          (fun z => δ * finiteHorizonRuntime P target t z +
             finiteStoppedPotential P target potential t z) hrec x
        calc
          potential x ≤ δ + expectedValueAfter P potential x := hd
          _ ≤ δ + expectedValueAfter P
              (fun z => δ * finiteHorizonRuntime P target t z +
                finiteStoppedPotential P target potential t z) x := by
                  linarith
          _ = δ * finiteHorizonRuntime P target (t + 1) x +
              finiteStoppedPotential P target potential (t + 1) x := by
                rw [expectedValueAfter_add, expectedValueAfter_const_mul]
                rw [finiteHorizonRuntime_succ_of_not_mem P target t x hx]
                simp only [finiteStoppedPotential, if_neg hx]
                -- The remaining syntactic difference is the defining finite sum
                -- of `expectedValueAfter`, not a missing drift estimate.
                simp only [expectedValueAfter]
                ring


open MeasureTheory
open scoped BigOperators MeasureTheory

private theorem stoppedDrop_eq_finiteSum
    {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (m : ℕ) :
    X 0 - stoppedProcess X τ m =
      ∑ t ∈ Finset.range m,
        ({ω : Ω | (t : ℕ∞) < τ ω}).indicator (X t - X (t + 1)) := by
  classical
  let θ : Ω → ℕ∞ := fun ω => min (m : ℕ∞) (τ ω)
  have hθ : ∀ ω, θ ω ≤ (m : ℕ∞) := fun ω => min_le_left _ _
  have hzero : (fun _ : Ω => (0 : ℕ∞)) ≤ θ := fun _ => bot_le
  have htel := stoppedValue_sub_eq_sum'
    (u := fun t ω => -X t ω) (τ := fun _ : Ω => (0 : ℕ∞))
    (π := θ) (N := m) hzero hθ
  have hleft :
      stoppedValue (fun t ω => -X t ω) θ -
          stoppedValue (fun t ω => -X t ω) (fun _ : Ω => (0 : ℕ∞)) =
        X 0 - stoppedProcess X τ m := by
    funext ω
    change -X (θ ω).untopA ω - -X 0 ω =
      X 0 ω - X (min (m : ℕ∞) (τ ω)).untopA ω
    dsimp [θ]
    ring
  rw [hleft] at htel
  refine htel.trans ?_
  funext ω
  simp only [Finset.sum_apply, Finset.sum_range_succ, Set.indicator_apply,
    Set.mem_setOf_eq, Pi.sub_apply]
  have hlast : ¬ ((0 : ℕ∞) ≤ (m : ℕ∞) ∧ (m : ℕ∞) < θ ω) := by
    intro h
    exact (not_lt_of_ge (hθ ω)) h.2
  rw [if_neg hlast, add_zero]
  apply Finset.sum_congr rfl
  intro t ht
  have htm : (t : ℕ∞) < (m : ℕ∞) := by
    exact_mod_cast Finset.mem_range.mp ht
  by_cases htτ : (t : ℕ∞) < τ ω <;>
    simp [θ, htm, htτ, sub_eq_add_neg, add_comm]

/-- Conditional stopped-increment identity for arbitrary adapted real processes,
retaining terminal overshoots and requiring integrability only through the horizon. -/
theorem adapted_stopped_conditionalDrift_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X)
    (τ : Ω → WithTop ℕ)
    (hτ : IsStoppingTime ℱ τ)
    (m : ℕ)
    (hInt : ∀ t ≤ m, Integrable (X t) μ) :
    μ[X 0 - stoppedProcess X τ m | ℱ 0] =ᵐ[μ]
      ∑ t ∈ Finset.range m,
        μ[({ω : Ω | (t : WithTop ℕ) < τ ω}).indicator
          (X t - μ[X (t + 1) | ℱ t]) | ℱ 0] := by
  classical
  let S : ℕ → Set Ω := fun t => {ω | (t : WithTop ℕ) < τ ω}
  let D : ℕ → Ω → ℝ := fun t => (S t).indicator (X t - X (t + 1))
  have hS (t : ℕ) : MeasurableSet[ℱ t] (S t) := by
    convert (hτ t).compl using 1
    ext ω
    simp only [S, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rfl
  have hD (t : ℕ) (ht : t ∈ Finset.range m) : Integrable (D t) μ := by
    have htm : t < m := Finset.mem_range.mp ht
    exact ((hInt t (by omega)).sub (hInt (t + 1) (by omega))).indicator (ℱ.le t _ (hS t))
  have hterm (t : ℕ) (ht : t ∈ Finset.range m) :
      μ[D t | ℱ 0] =ᵐ[μ]
        μ[(S t).indicator (X t - μ[X (t + 1) | ℱ t]) | ℱ 0] := by
    have htm : t < m := Finset.mem_range.mp ht
    have hit : Integrable (X t) μ := hInt t (by omega)
    have hinext : Integrable (X (t + 1)) μ := hInt (t + 1) (by omega)
    have hdrop : μ[X t - X (t + 1) | ℱ t] =ᵐ[μ] X t - μ[X (t + 1) | ℱ t] := by
      have h := condExp_sub hit hinext (ℱ t)
      rw [condExp_of_stronglyMeasurable (ℱ.le t) (hX t) hit] at h
      exact h
    have hinner : μ[D t | ℱ t] =ᵐ[μ]
        (S t).indicator (X t - μ[X (t + 1) | ℱ t]) := by
      change μ[(S t).indicator (X t - X (t + 1)) | ℱ t] =ᵐ[μ] _
      refine (condExp_indicator (hit.sub hinext) (hS t)).trans ?_
      filter_upwards [hdrop] with ω hω
      by_cases hs : ω ∈ S t
      · simpa only [Set.indicator_of_mem hs] using hω
      · simp only [Set.indicator_of_notMem hs]
    calc
      μ[D t | ℱ 0] =ᵐ[μ] μ[μ[D t | ℱ t] | ℱ 0] :=
        (ℱ.condExp_condExp (D t) (Nat.zero_le t)).symm
      _ =ᵐ[μ] μ[(S t).indicator (X t - μ[X (t + 1) | ℱ t]) | ℱ 0] :=
        condExp_congr_ae hinner
  have hpath : X 0 - stoppedProcess X τ m = ∑ t ∈ Finset.range m, D t := by
    convert stoppedDrop_eq_finiteSum X τ m using 1; rfl
  calc
    μ[X 0 - stoppedProcess X τ m | ℱ 0] = μ[∑ t ∈ Finset.range m, D t | ℱ 0] := by rw [hpath]
    _ =ᵐ[μ] ∑ t ∈ Finset.range m, μ[D t | ℱ 0] := condExp_finsetSum hD (ℱ 0)
    _ =ᵐ[μ] _ := by
      have hall := (Filter.eventually_all_finset (Finset.range m)).2 hterm
      filter_upwards [hall] with ω hω
      simpa only [Finset.sum_apply, S] using Finset.sum_congr rfl (fun t ht => hω t ht)


private theorem stoppedClock_eq_finiteSum {Ω : Type*} (τ : Ω → ℕ∞) (m : ℕ) :
    stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) τ m =
      ∑ t ∈ Finset.range m, ({ω : Ω | (t : ℕ∞) < τ ω}).indicator (fun _ => (1 : ℝ)) := by
  classical
  have h := stoppedDrop_eq_finiteSum (fun (t : ℕ) (_ : Ω) => -(t : ℝ)) τ m
  have hleft : (fun _ : Ω => -(0 : ℝ)) -
      stoppedProcess (fun (t : ℕ) (_ : Ω) => -(t : ℝ)) τ m =
        stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) τ m := by
    funext ω
    change -(0 : ℝ) - -((min (m : ℕ∞) (τ ω)).untopA : ℝ) =
      ((min (m : ℕ∞) (τ ω)).untopA : ℝ)
    ring
  have hinc (t : ℕ) : (fun _ : Ω => -(t : ℝ)) -
      (fun _ : Ω => -((t + 1 : ℕ) : ℝ)) = (fun _ : Ω => (1 : ℝ)) := by
    funext ω
    simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one]
    ring
  simp only [Nat.cast_zero] at h
  rw [hleft] at h
  simpa only [hinc] using h

/-- Finite conditional drift inequalities against the actual stopped natural clock.
Each direction requires only its own history-drift bound; overshoots are retained. -/
theorem adapted_stopped_conditionalDrift_bounds
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ)
    (m : ℕ) (hInt : ∀ t ≤ m, Integrable (X t) μ) (δlo δhi : ℝ) :
    let C : Ω → ℝ := stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) τ m
    ((∀ t < m, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
        δlo ≤ X t ω - μ[X (t + 1) | ℱ t] ω) →
      ∀ᵐ ω ∂μ, δlo * μ[C | ℱ 0] ω ≤ μ[X 0 - stoppedProcess X τ m | ℱ 0] ω) ∧
    ((∀ t < m, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
        X t ω - μ[X (t + 1) | ℱ t] ω ≤ δhi) →
      ∀ᵐ ω ∂μ, μ[X 0 - stoppedProcess X τ m | ℱ 0] ω ≤ δhi * μ[C | ℱ 0] ω) := by
  classical
  let S : ℕ → Set Ω := fun t => {ω | (t : WithTop ℕ) < τ ω}
  let A : ℕ → Ω → ℝ := fun t => (S t).indicator (fun _ => (1 : ℝ))
  let B : ℕ → Ω → ℝ := fun t => (S t).indicator (X t - μ[X (t + 1) | ℱ t])
  let C : Ω → ℝ := stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) τ m
  let R : Ω → ℝ := ∑ t ∈ Finset.range m, B t
  have hS (t : ℕ) : MeasurableSet[ℱ t] (S t) := by
    convert (hτ t).compl using 1
    ext ω
    simp only [S, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rfl
  have hAInt (t : ℕ) : Integrable (A t) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le t _ (hS t))
  have hBInt (t : ℕ) (ht : t ∈ Finset.range m) : Integrable (B t) μ := by
    have htm : t < m := Finset.mem_range.mp ht
    exact ((hInt t (by omega)).sub
      (integrable_condExp : Integrable (μ[X (t + 1) | ℱ t]) μ)).indicator (ℱ.le t _ (hS t))
  have hCeq : C = ∑ t ∈ Finset.range m, A t := by
    convert stoppedClock_eq_finiteSum τ m using 1
    rfl
  have hCInt : Integrable C μ := by
    rw [hCeq]
    exact integrable_finsetSum' (Finset.range m) (fun t _ => hAInt t)
  have hRInt : Integrable R μ := integrable_finsetSum' (Finset.range m) hBInt
  have hident : μ[X 0 - stoppedProcess X τ m | ℱ 0] =ᵐ[μ]
      ∑ t ∈ Finset.range m, μ[B t | ℱ 0] := by
    simpa only [B, S] using adapted_stopped_conditionalDrift_identity μ ℱ X hX τ hτ m hInt
  have hsum : μ[R | ℱ 0] =ᵐ[μ] ∑ t ∈ Finset.range m, μ[B t | ℱ 0] := condExp_finsetSum hBInt (ℱ 0)
  have hres : μ[X 0 - stoppedProcess X τ m | ℱ 0] =ᵐ[μ] μ[R | ℱ 0] := hident.trans hsum.symm
  have hscale (δ : ℝ) : μ[(fun ω => δ * C ω) | ℱ 0] =ᵐ[μ] fun ω => δ * μ[C | ℱ 0] ω := by
    have hl : δ • C = (fun ω => δ * C ω) := by
      funext ω
      exact smul_eq_mul δ (C ω)
    have hr : δ • μ[C | ℱ 0] = (fun ω => δ * μ[C | ℱ 0] ω) := by
      funext ω
      exact smul_eq_mul δ (μ[C | ℱ 0] ω)
    simpa only [hl, hr] using (condExp_smul (μ := μ) δ C (ℱ 0))
  constructor
  · intro hlo
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range m,
        (t : WithTop ℕ) < τ ω → δlo ≤ X t ω - μ[X (t + 1) | ℱ t] ω :=
      (Filter.eventually_all_finset (Finset.range m)).2 (fun t ht => hlo t (Finset.mem_range.mp ht))
    have hpoint : (fun ω => δlo * C ω) ≤ᵐ[μ] R := by
      filter_upwards [hall] with ω hω
      rw [hCeq]
      simp only [R, Finset.sum_apply, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      by_cases hs : ω ∈ S t
      · simpa only [A, B, Set.indicator_of_mem hs, Pi.sub_apply, mul_one] using hω t ht hs
      · simp only [A, B, Set.indicator_of_notMem hs, mul_zero, le_refl]
    have hmono := condExp_mono (m := ℱ 0) (hCInt.const_mul δlo) hRInt hpoint
    filter_upwards [hmono, hscale δlo, hres] with ω hω hs hr
    calc
      δlo * μ[C | ℱ 0] ω = μ[(fun ω => δlo * C ω) | ℱ 0] ω := hs.symm
      _ ≤ μ[R | ℱ 0] ω := hω
      _ = μ[X 0 - stoppedProcess X τ m | ℱ 0] ω := hr.symm
  · intro hhi
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range m,
        (t : WithTop ℕ) < τ ω → X t ω - μ[X (t + 1) | ℱ t] ω ≤ δhi :=
      (Filter.eventually_all_finset (Finset.range m)).2 (fun t ht => hhi t (Finset.mem_range.mp ht))
    have hpoint : R ≤ᵐ[μ] (fun ω => δhi * C ω) := by
      filter_upwards [hall] with ω hω
      rw [hCeq]
      simp only [R, Finset.sum_apply, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      by_cases hs : ω ∈ S t
      · simpa only [A, B, Set.indicator_of_mem hs, Pi.sub_apply, mul_one] using hω t ht hs
      · simp only [A, B, Set.indicator_of_notMem hs, mul_zero, le_refl]
    have hmono := condExp_mono (m := ℱ 0) hRInt (hCInt.const_mul δhi) hpoint
    filter_upwards [hmono, hscale δhi, hres] with ω hω hs hr
    calc
      μ[X 0 - stoppedProcess X τ m | ℱ 0] ω = μ[R | ℱ 0] ω := hr
      _ ≤ μ[(fun ω => δhi * C ω) | ℱ 0] ω := hω
      _ = δhi * μ[C | ℱ 0] ω := hs


open scoped ENNReal Classical

private theorem firstHit_terminal_envelope {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℝ) :
    let T := hittingAfter X (Set.Iic k) 0
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    (∀ ω, 0 ≤ X 0 ω - Y ω) ∧
      ∀ m ω, X 0 ω - stoppedProcess X T m ω ≤ X 0 ω - Y ω := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  have hY (ω : Ω) (hT : T ω ≠ ⊤) : X (T ω).untopA ω ≤ k := by
    exact hittingAfter_mem_set_of_ne_top hT
  have hbefore (ω : Ω) (t : ℕ) (ht : (t : WithTop ℕ) < T ω) : k < X t ω := by
    exact lt_of_not_ge (notMem_of_lt_hittingAfter ht (Nat.zero_le t))
  have hdom (m : ℕ) (ω : Ω) :
      (if T ω = ⊤ then k else X (T ω).untopA ω) ≤ stoppedProcess X T m ω := by
    by_cases ht : T ω = ⊤
    · simp only [ht, if_pos, stoppedProcess, min_eq_left le_top]
      exact (hbefore ω m (by simp [ht])).le
    · rw [if_neg ht]
      by_cases hm : T ω ≤ (m : WithTop ℕ)
      · change X (T ω).untopA ω ≤ X (min (m : WithTop ℕ) (T ω)).untopA ω
        rw [min_eq_right hm]
      · have hmt : (m : WithTop ℕ) < T ω := lt_of_not_ge hm
        change X (T ω).untopA ω ≤ X (min (m : WithTop ℕ) (T ω)).untopA ω
        rw [min_eq_left hmt.le]
        exact (hY ω ht).trans (hbefore ω m hmt).le
  constructor
  · intro ω
    have h := hdom 0 ω
    simpa [stoppedProcess] using sub_nonneg.mpr h
  · intro m ω
    exact sub_le_sub_left (hdom m ω) _

private theorem firstHit_terminal_measurable {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (k : ℝ) :
    let T := hittingAfter X (Set.Iic k) 0
    Measurable (fun ω => if T ω = ⊤ then k else X (T ω).untopA ω) := by
  classical
  let T := hittingAfter X (Set.Iic k) 0
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hstop : Measurable (stoppedValue X T) :=
    (measurable_stoppedValue hX.isStronglyProgressive_of_discrete hT).mono hT.measurableSpace_le le_rfl
  exact measurable_const.piecewise hT.measurableSet_eq_top hstop

private theorem enatClock_eq_tsum (a : ℕ∞) :
    a.toENNReal = ∑' t : ℕ, if (t : ℕ∞) < a then (1 : ℝ≥0∞) else 0 := by
  classical
  cases a with
  | top =>
      simp
  | coe n =>
      change (n : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < (n : ℕ∞) then 1 else 0
      have hs : ∀ t ∉ Finset.range n,
          (if (t : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) = 0 := by
        intro t ht
        have htn : ¬ t < n := by simpa only [Finset.mem_range] using ht
        simp [htn]
      rw [tsum_eq_sum (s := Finset.range n) hs]
      calc
        (n : ℝ≥0∞) = ∑ _t ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t ht
          have htn : (t : ℕ∞) < (n : ℕ∞) := by exact_mod_cast Finset.mem_range.mp ht
          simp only [if_pos htn]

private theorem adapted_stopped_extendedBudget_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ)
    (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      δ ≤ X t ω - μ[X (t + 1) | ℱ t] ω)
    (B : Ω → ℝ) (hB : ∀ᵐ ω ∂μ, 0 ≤ B ω)
    (hbudget : ∀ m, ∀ᵐ ω ∂μ, X 0 ω - stoppedProcess X τ m ω ≤ B ω) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal δ * μ⁻[fun ω => (τ ω).toENNReal | ℱ 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω := by
  classical
  let S : ℕ → Set Ω := fun t => {ω | (t : ℕ∞) < τ ω}
  let A : ℕ → Ω → ℝ := fun t => (S t).indicator (fun _ => (1 : ℝ))
  let I : ℕ → Ω → ℝ≥0∞ := fun t => (S t).indicator (fun _ => (1 : ℝ≥0∞))
  let C : ℕ → Ω → ℝ := fun m => stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) τ m
  let D : ℕ → Ω → ℝ := fun m => X 0 - stoppedProcess X τ m
  let P : ℕ → Ω → ℝ := fun m ω => max (D m ω) 0
  have hS (t : ℕ) : MeasurableSet[ℱ t] (S t) := hτ.measurableSet_gt t
  have hImeas (t : ℕ) : AEMeasurable (I t) μ :=
    (measurable_const.indicator (ℱ.le t _ (hS t))).aemeasurable
  have hAnonneg (t : ℕ) (ω : Ω) : 0 ≤ A t ω := by
    by_cases hs : ω ∈ S t <;> simp [A, hs]
  have hCeq (m : ℕ) : C m = ∑ t ∈ Finset.range m, A t := by
    convert stoppedClock_eq_finiteSum τ m using 1
  have hCInt (m : ℕ) : Integrable (C m) μ :=
    integrable_stoppedProcess hτ (fun t => integrable_const (t : ℝ)) m
  have hCnonneg (m : ℕ) (ω : Ω) : 0 ≤ C m ω := by
    change 0 ≤ ((min (m : ℕ∞) (τ ω)).untopA : ℝ)
    positivity
  have hDInt (m : ℕ) : Integrable (D m) μ :=
    (hInt 0).sub (integrable_stoppedProcess hτ hInt m)
  have hPInt (m : ℕ) : Integrable (P m) μ := (hDInt m).pos_part
  have hPnonneg (m : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ P m ω :=
    Filter.Eventually.of_forall (fun ω => le_max_right (D m ω) 0)
  have hfiniteClock (m : ℕ) :
      (fun ω => ENNReal.ofReal (C m ω)) = ∑ t ∈ Finset.range m, I t := by
    funext ω
    rw [congrFun (hCeq m) ω]
    simp only [Finset.sum_apply]
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => hAnonneg t ω)]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hs : ω ∈ S t <;> simp [A, I, hs]
  have hclock : (fun ω => (τ ω).toENNReal) = ∑' t, I t := by
    funext ω
    rw [ENNReal.tsum_apply]
    simpa only [I, S, Set.indicator_apply, Set.mem_setOf_eq] using enatClock_eq_tsum (τ ω)
  have hfinite (m : ℕ) : ∀ᵐ ω ∂μ,
      ENNReal.ofReal δ * μ⁻[fun ω => ENNReal.ofReal (C m ω) | ℱ 0] ω ≤
        μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω := by
    have hf : ∀ᵐ ω ∂μ, δ * μ[C m | ℱ 0] ω ≤ μ[D m | ℱ 0] ω := by
      exact (adapted_stopped_conditionalDrift_bounds μ ℱ X hX τ hτ m
        (fun t _ => hInt t) δ 0).1 (fun t _ => hstep t)
    have hmonoD : μ[D m | ℱ 0] ≤ᵐ[μ] μ[P m | ℱ 0] :=
      condExp_mono (hDInt m) (hPInt m)
        (Filter.Eventually.of_forall (fun ω => le_max_left (D m ω) 0))
    have hPB : (fun ω => ENNReal.ofReal (P m ω)) ≤ᵐ[μ]
        (fun ω => ENNReal.ofReal (B ω)) := by
      filter_upwards [hB, hbudget m] with ω hb hd
      apply ENNReal.ofReal_le_ofReal
      exact max_le_iff.mpr ⟨hd, hb⟩
    have hmonoL := condLExp_mono (mΩ := ℱ 0) hPB
    have hc := condLExp_ofReal (ℱ 0) (hCInt m) (Filter.Eventually.of_forall (hCnonneg m))
    have hp := condLExp_ofReal (ℱ 0) (hPInt m) (hPnonneg m)
    filter_upwards [hf, hmonoD, hmonoL, hc, hp] with ω hfω hdω hbω hcω hpω
    calc
      ENNReal.ofReal δ * μ⁻[fun ω => ENNReal.ofReal (C m ω) | ℱ 0] ω =
          ENNReal.ofReal (δ * μ[C m | ℱ 0] ω) := by rw [hcω, ENNReal.ofReal_mul hδ.le]
      _ ≤ ENNReal.ofReal (μ[D m | ℱ 0] ω) := ENNReal.ofReal_le_ofReal hfω
      _ ≤ ENNReal.ofReal (μ[P m | ℱ 0] ω) := ENNReal.ofReal_le_ofReal hdω
      _ = μ⁻[fun ω => ENNReal.ofReal (P m ω) | ℱ 0] ω := hpω.symm
      _ ≤ μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω := hbω
  have hpartial (m : ℕ) : ∀ᵐ ω ∂μ,
      (∑ t ∈ Finset.range m, ENNReal.ofReal δ * μ⁻[I t | ℱ 0] ω) ≤
        μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω := by
    have hc : μ⁻[fun ω => ENNReal.ofReal (C m ω) | ℱ 0] =ᵐ[μ]
        ∑ t ∈ Finset.range m, μ⁻[I t | ℱ 0] := by
      rw [hfiniteClock m]
      exact condLExp_finsetSum (ℱ 0) (Finset.range m) hImeas
    filter_upwards [hfinite m, hc] with ω hω hcω
    rw [hcω] at hω
    simpa only [Finset.sum_apply, Finset.mul_sum] using hω
  have hwhole : μ⁻[fun ω => (τ ω).toENNReal | ℱ 0] =ᵐ[μ] ∑' t, μ⁻[I t | ℱ 0] := by
    rw [hclock]
    exact condLExp_tsum (ℱ 0) hImeas
  filter_upwards [ae_all_iff.2 hpartial, hwhole] with ω hω hw
  rw [hw, ENNReal.tsum_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_of_sum_range_le hω

/-- Extended conditional upper runtime bound for the actual first hit of a lower threshold.
The terminal budget preserves overshoots and infinity without requiring terminal or runtime integrability. -/
theorem adapted_firstHit_conditionalRuntime_le_extendedBudget
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (k δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        δ ≤ X t ω - μ[X (t + 1) | ℱ t] ω) :
    let T := hittingAfter X (Set.Iic k) 0
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    ∀ᵐ ω ∂μ, ENNReal.ofReal δ * μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (X 0 ω - Y ω) | ℱ 0] ω := by
  classical
  let T := hittingAfter X (Set.Iic k) 0
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hY : Measurable Y := firstHit_terminal_measurable ℱ X hX k
  have hB : Measurable (fun ω => X 0 ω - Y ω) :=
    ((hX 0).measurable.mono (ℱ.le 0) le_rfl).sub hY
  have henv := firstHit_terminal_envelope X k
  exact adapted_stopped_extendedBudget_upper μ ℱ X hX hInt T hT δ hδ hstep
    (fun ω => X 0 ω - Y ω) (Filter.Eventually.of_forall henv.1)
    (fun m => Filter.Eventually.of_forall (henv.2 m))


/-- Ordinary residual-sensitive actual first-hit bound. Finite expected runtime and
almost-sure hitting are derived from terminal integrability, not assumed. -/
theorem adapted_firstHit_conditionalRuntime_le_residual
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (k δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        δ ≤ X t ω - μ[X (t + 1) | ℱ t] ω) :
    let T := hittingAfter X (Set.Iic k) 0
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    Integrable Y μ →
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | ℱ 0] ω ≤
        (X 0 ω - μ[Y | ℱ 0] ω) / δ := by
  classical
  dsimp only
  intro hYInt
  let T := hittingAfter X (Set.Iic k) 0
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  let B : Ω → ℝ := fun ω => X 0 ω - Y ω
  let R : Ω → ℝ≥0∞ := fun ω => ENat.toENNReal (T ω)
  let Z : Ω → ℝ := fun ω => ((T ω).untopA : ℝ)
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hTmeas : Measurable T := by
    apply measurable_of_Iic
    intro a
    cases a with
    | top => simp
    | coe n => exact ℱ.le n _ (hT n)
  have hRmeas : Measurable R :=
    (measurable_of_countable (fun t : WithTop ℕ => ENat.toENNReal t)).comp hTmeas
  have hBInt : Integrable B μ := (hInt 0).sub hYInt
  have hBnonneg : ∀ᵐ ω ∂μ, 0 ≤ B ω :=
    Filter.Eventually.of_forall (firstHit_terminal_envelope X k).1
  have hbudgetFinite : (∫⁻ ω, ENNReal.ofReal (B ω) ∂μ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hBInt hBnonneg]
    exact ENNReal.ofReal_ne_top
  have hmain : ∀ᵐ ω ∂μ, ENNReal.ofReal δ * μ⁻[R | ℱ 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω :=
    adapted_firstHit_conditionalRuntime_le_extendedBudget μ ℱ X hX hInt k δ hδ hstep
  have hineq : ENNReal.ofReal δ * (∫⁻ ω, R ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ := by
    have h := lintegral_mono_ae hmain
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_condLExp (ℱ.le 0), lintegral_condLExp (ℱ.le 0)] at h
    exact h
  have hfinite : (∫⁻ ω, R ω ∂μ) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h := hineq
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne'] at h
    exact hbudgetFinite (top_unique h)
  have hRne : ∀ᵐ ω ∂μ, R ω ≠ ∞ :=
    (ae_lt_top' hRmeas.aemeasurable hfinite.ne).mono (fun _ h => h.ne)
  have hTfinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
    filter_upwards [hRne] with ω hr
    intro ht
    exact hr (by dsimp only [R]; rw [ht]; rfl)
  have hZR : Z =ᵐ[μ] fun ω => (R ω).toReal := by
    filter_upwards [hTfinite] with ω ht
    change ((T ω).untopA : ℝ) = (ENat.toENNReal (T ω)).toReal
    lift T ω to ℕ using ht with n hn
    change (n : ℝ) = (n : ℝ≥0∞).toReal
    exact (ENNReal.toReal_natCast n).symm
  have hZInt : Integrable Z μ :=
    ((integrable_toReal_iff hRmeas.aemeasurable hRne).2 hfinite.ne).congr hZR.symm
  have hclockCond : (fun ω => (μ⁻[R | ℱ 0] ω).toReal) =ᵐ[μ] μ[Z | ℱ 0] :=
    (toReal_condLExp (ℱ 0) hRmeas.aemeasurable hfinite.ne).trans (condExp_congr_ae hZR).symm
  have hbudgetCond : μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] =ᵐ[μ]
      fun ω => ENNReal.ofReal (μ[B | ℱ 0] ω) := condLExp_ofReal (ℱ 0) hBInt hBnonneg
  have hbudgetCondNonneg : ∀ᵐ ω ∂μ, 0 ≤ μ[B | ℱ 0] ω := condExp_nonneg hBnonneg
  have hres : μ[B | ℱ 0] =ᵐ[μ] X 0 - μ[Y | ℱ 0] := by
    have h := condExp_sub (hInt 0) hYInt (ℱ 0)
    rw [condExp_of_stronglyMeasurable (ℱ.le 0) (hX 0) (hInt 0)] at h
    exact h
  refine ⟨hfinite, hTfinite, hZInt, ?_⟩
  filter_upwards [hmain, hclockCond, hbudgetCond, hbudgetCondNonneg, hres] with ω hm hc hb hbn hr
  have hright : μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω ≠ ∞ := by
    rw [hb]
    exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, hc, hb,
    ENNReal.toReal_ofReal hbn, hr] at hreal
  apply (le_div_iff₀ hδ).2
  simpa only [Pi.sub_apply, mul_comm] using hreal



open scoped NNReal

private theorem condLExp_predictable_indicator
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (t : ℕ)
    (S : Set Ω) (hS : MeasurableSet[ℱ t] S) (f : Ω → ℝ≥0∞) :
    μ⁻[S.indicator f | ℱ 0] =ᵐ[μ] μ⁻[S.indicator (μ⁻[f | ℱ t]) | ℱ 0] := by
  classical
  refine (ae_eq_condLExp (ℱ.le 0) μ (S.indicator f)
    (measurable_condLExp (ℱ 0) μ (S.indicator (μ⁻[f | ℱ t]))) ?_).symm
  intro A hA
  rw [setLIntegral_condLExp (ℱ.le 0) μ _ hA,
    setLIntegral_indicator (ℱ.le t _ hS),
    setLIntegral_condLExp (ℱ.le t) μ f (hS.inter (ℱ.mono (Nat.zero_le t) _ hA)),
    setLIntegral_indicator (ℱ.le t _ hS)]

/-- Actual stopped absolute variation is controlled by the conditional extended first-hit clock.
Only the source nonnegative conditional absolute-step bound is assumed; no integrability premise. -/
theorem adapted_firstHit_conditionalAbsoluteVariation_le_clock
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X) (k : ℝ) (c : ℝ≥0)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω - X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    ∀ᵐ ω ∂μ,
      μ⁻[fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
        ENNReal.ofReal |X (t+1) ω - X t ω| else 0 | ℱ 0] ω ≤
      (c : ℝ≥0∞) * μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  let S : ℕ → Set Ω := fun t => {ω | (t : WithTop ℕ) < T ω}
  let f : ℕ → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal |X (t+1) ω - X t ω|
  let J : ℕ → Ω → ℝ≥0∞ := fun t => (S t).indicator (f t)
  let I : ℕ → Ω → ℝ≥0∞ := fun t => (S t).indicator (fun _ => 1)
  let V : Ω → ℝ≥0∞ := fun ω => ∑' t : ℕ,
    if (t : WithTop ℕ) < T ω then ENNReal.ofReal |X (t+1) ω-X t ω| else 0
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hS (t : ℕ) : MeasurableSet[ℱ t] (S t) := hT.measurableSet_gt t
  have hXm (t : ℕ) : Measurable (X t) := (hX t).measurable.mono (ℱ.le t) le_rfl
  have hf (t : ℕ) : Measurable (f t) := ((hXm (t+1)).sub (hXm t)).abs.ennreal_ofReal
  have hJ (t : ℕ) : AEMeasurable (J t) μ := ((hf t).indicator (ℱ.le t _ (hS t))).aemeasurable
  have hI (t : ℕ) : AEMeasurable (I t) μ := (measurable_const.indicator (ℱ.le t _ (hS t))).aemeasurable
  have hterm (t : ℕ) : ∀ᵐ ω ∂μ,
      μ⁻[J t | ℱ 0] ω ≤ (c : ℝ≥0∞)*μ⁻[I t | ℱ 0] ω := by
    have hid := condLExp_predictable_indicator μ ℱ t (S t) (hS t) (f t)
    have hp : (S t).indicator (μ⁻[f t | ℱ t]) ≤ᵐ[μ] (c : ℝ≥0∞) • I t := by
      filter_upwards [hstep t] with ω hω
      by_cases hs : ω ∈ S t
      · simpa only [I, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hs, mul_one] using hω hs
      · simp only [I, Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hs, mul_zero, le_refl]
    have hm := condLExp_mono (mΩ := ℱ 0) hp
    have hc := condLExp_smul' (mΩ := ℱ 0) (P := μ) (I t)
      (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top
    filter_upwards [hid,hm,hc] with ω hi hmono hscale
    calc
      μ⁻[J t | ℱ 0] ω = μ⁻[(S t).indicator (μ⁻[f t | ℱ t]) | ℱ 0] ω := hi
      _ ≤ μ⁻[(c : ℝ≥0∞) • I t | ℱ 0] ω := hmono
      _ = (c : ℝ≥0∞)*μ⁻[I t | ℱ 0] ω := by simpa only [Pi.smul_apply,smul_eq_mul] using hscale
  have hVeq : V = ∑' t, J t := by
    funext ω
    rw [ENNReal.tsum_apply]
    simp only [V,J,S,f,Set.indicator_apply,Set.mem_setOf_eq]
  have hclock : (fun ω => ENat.toENNReal (T ω)) = ∑' t, I t := by
    funext ω
    rw [ENNReal.tsum_apply]
    rw [enatClock_eq_tsum (T ω)]
    apply tsum_congr
    intro t
    simp only [I, S, Set.indicator_apply, Set.mem_setOf_eq]
    congr 1
  have hv : μ⁻[V | ℱ 0] =ᵐ[μ] ∑' t, μ⁻[J t | ℱ 0] := by
    rw [hVeq]
    exact condLExp_tsum (ℱ 0) hJ
  have hc : μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] =ᵐ[μ] ∑' t, μ⁻[I t | ℱ 0] := by
    rw [hclock]
    exact condLExp_tsum (ℱ 0) hI
  filter_upwards [ae_all_iff.2 hterm,hv,hc] with ω hω hvω hcω
  change μ⁻[V | ℱ 0] ω ≤ _
  rw [hvω, ENNReal.tsum_apply]
  have hcw : μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω = ∑' t, μ⁻[I t | ℱ 0] ω := by
    simpa only [ENNReal.tsum_apply] using hcω
  calc
    (∑' t, μ⁻[J t | ℱ 0] ω) ≤ ∑' t, (c : ℝ≥0∞)*μ⁻[I t | ℱ 0] ω := ENNReal.tsum_le_tsum hω
    _ = (c : ℝ≥0∞)*(∑' t, μ⁻[I t | ℱ 0] ω) := ENNReal.tsum_mul_left
    _ = _ := congrArg (fun z : ℝ≥0∞ => (c : ℝ≥0∞)*z) hcw.symm

/-- On canonical bounded-conditional-clock slices, actual stopped absolute
variation is integrable and the actual first hit is almost surely finite. -/
theorem adapted_firstHit_variation_integrable_on_clockSlice
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (k : ℝ) (c M : ℝ≥0)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    let R := fun ω => ENat.toENNReal (T ω)
    let V := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t + 1) ω - X t ω| else 0
    let A := {ω | μ⁻[R | ℱ 0] ω ≤ (M : ℝ≥0∞)}
    (∫⁻ ω in A, R ω ∂μ) ≤ (M : ℝ≥0∞) ∧
    (∫⁻ ω in A, V ω ∂μ) ≤ (c : ℝ≥0∞) * (M : ℝ≥0∞) ∧
    (∀ᵐ ω ∂μ.restrict A, T ω ≠ ⊤) ∧
    (∀ᵐ ω ∂μ.restrict A, V ω ≠ ∞) ∧
    Integrable (fun ω => (V ω).toReal) (μ.restrict A) := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  let R : Ω → ℝ≥0∞ := fun ω => ENat.toENNReal (T ω)
  let V : Ω → ℝ≥0∞ := fun ω => ∑' t : ℕ,
    if (t : WithTop ℕ) < T ω then ENNReal.ofReal |X (t + 1) ω - X t ω| else 0
  let A : Set Ω := {ω | μ⁻[R | ℱ 0] ω ≤ (M : ℝ≥0∞)}
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hTmeas : Measurable T := by
    apply measurable_of_Iic
    intro a
    cases a with
    | top => simp
    | coe n => exact ℱ.le n _ (hT n)
  have hRmeas : Measurable R :=
    (measurable_of_countable (fun t : WithTop ℕ => ENat.toENNReal t)).comp hTmeas
  have hXm (t : ℕ) : Measurable (X t) := (hX t).measurable.mono (ℱ.le t) le_rfl
  have hVmeas : Measurable V := by
    apply Measurable.tsum
    intro t
    exact (((hXm (t + 1)).sub (hXm t)).abs.ennreal_ofReal).piecewise
      (ℱ.le t _ (hT.measurableSet_gt t)) measurable_const
  have hA0 : MeasurableSet[ℱ 0] A :=
    measurableSet_le (measurable_condLExp (ℱ 0) μ R) measurable_const
  have hA : MeasurableSet A := ℱ.le 0 _ hA0
  have hmeasure : μ A ≤ (1 : ℝ≥0∞) := by
    simpa using (measure_mono (Set.subset_univ A) : μ A ≤ μ Set.univ)
  have hclock : (∫⁻ ω in A, R ω ∂μ) ≤ (M : ℝ≥0∞) := by
    calc
      _ = ∫⁻ ω in A, μ⁻[R | ℱ 0] ω ∂μ := (setLIntegral_condLExp (ℱ.le 0) μ R hA0).symm
      _ ≤ ∫⁻ _ω in A, (M : ℝ≥0∞) ∂μ := setLIntegral_mono' hA (fun ω hω => hω)
      _ = (M : ℝ≥0∞) * μ A := setLIntegral_const A (M : ℝ≥0∞)
      _ ≤ (M : ℝ≥0∞) := by simpa only [mul_one] using mul_le_mul_right hmeasure (M : ℝ≥0∞)
  have hv : ∀ᵐ ω ∂μ, μ⁻[V | ℱ 0] ω ≤ (c : ℝ≥0∞) * μ⁻[R | ℱ 0] ω :=
    adapted_firstHit_conditionalAbsoluteVariation_le_clock μ ℱ X hX k c hstep
  have hvbound : ∀ᵐ ω ∂μ, ω ∈ A → μ⁻[V | ℱ 0] ω ≤ (c : ℝ≥0∞) * (M : ℝ≥0∞) := by
    filter_upwards [hv] with ω hω hmem
    exact hω.trans (mul_le_mul_right hmem (c : ℝ≥0∞))
  have hvariation : (∫⁻ ω in A, V ω ∂μ) ≤ (c : ℝ≥0∞) * (M : ℝ≥0∞) := by
    calc
      _ = ∫⁻ ω in A, μ⁻[V | ℱ 0] ω ∂μ := (setLIntegral_condLExp (ℱ.le 0) μ V hA0).symm
      _ ≤ ∫⁻ _ω in A, (c : ℝ≥0∞) * (M : ℝ≥0∞) ∂μ := setLIntegral_mono_ae' hA hvbound
      _ = ((c : ℝ≥0∞) * (M : ℝ≥0∞)) * μ A := setLIntegral_const A _
      _ ≤ (c : ℝ≥0∞) * (M : ℝ≥0∞) := by
        simpa only [mul_one] using mul_le_mul_right hmeasure ((c : ℝ≥0∞) * (M : ℝ≥0∞))
  have hclockFinite : (∫⁻ ω in A, R ω ∂μ) < ∞ := hclock.trans_lt ENNReal.coe_lt_top
  have hvariationFinite : (∫⁻ ω in A, V ω ∂μ) < ∞ := by
    apply hvariation.trans_lt
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_lt_top
  have hRne : ∀ᵐ ω ∂μ.restrict A, R ω ≠ ∞ :=
    (ae_lt_top' hRmeas.aemeasurable.restrict hclockFinite.ne).mono (fun _ h => h.ne)
  have hTfinite : ∀ᵐ ω ∂μ.restrict A, T ω ≠ ⊤ := by
    filter_upwards [hRne] with ω hr
    intro ht
    exact hr (by dsimp only [R]; rw [ht]; rfl)
  have hVne : ∀ᵐ ω ∂μ.restrict A, V ω ≠ ∞ :=
    (ae_lt_top' hVmeas.aemeasurable.restrict hvariationFinite.ne).mono (fun _ h => h.ne)
  have hVInt : Integrable (fun ω => (V ω).toReal) (μ.restrict A) :=
    integrable_toReal_of_lintegral_ne_top hVmeas.aemeasurable.restrict hvariationFinite.ne
  exact ⟨hclock, hvariation, hTfinite, hVne, hVInt⟩

private theorem stoppedResidual_abs_le_variation
    {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (m : ℕ) (ω : Ω)
    (hV : (∑' t : ℕ, if (t : ℕ∞) < τ ω then
      ENNReal.ofReal |X (t + 1) ω - X t ω| else 0) ≠ ∞) :
    |X 0 ω - stoppedProcess X τ m ω| ≤
      (∑' t : ℕ, if (t : ℕ∞) < τ ω then
        ENNReal.ofReal |X (t + 1) ω - X t ω| else 0).toReal := by
  classical
  let a : ℕ → ℝ := fun t => if (t : ℕ∞) < τ ω then |X (t + 1) ω - X t ω| else 0
  let d : ℕ → ℝ := fun t =>
    ({η : Ω | (t : ℕ∞) < τ η}).indicator (X t - X (t + 1)) ω
  let v : ℝ≥0∞ := ∑' t : ℕ, if (t : ℕ∞) < τ ω then
    ENNReal.ofReal |X (t + 1) ω - X t ω| else 0
  have ha (t : ℕ) : 0 ≤ a t := by dsimp only [a]; split <;> positivity
  have htel : X 0 ω - stoppedProcess X τ m ω = ∑ t ∈ Finset.range m, d t := by
    simpa only [d, Finset.sum_apply, Pi.sub_apply] using congrFun (stoppedDrop_eq_finiteSum X τ m) ω
  have htriangle : |X 0 ω - stoppedProcess X τ m ω| ≤ ∑ t ∈ Finset.range m, a t := by
    rw [htel]
    calc
      _ ≤ ∑ t ∈ Finset.range m, |d t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.range m, a t := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h : (t : ℕ∞) < τ ω <;> simp [d, a, Set.indicator_apply, h, abs_sub_comm]
  have hpartial : (∑ t ∈ Finset.range m, ENNReal.ofReal (a t)) ≤ v := by
    calc
      _ = ∑ t ∈ Finset.range m, if (t : ℕ∞) < τ ω then
          ENNReal.ofReal |X (t + 1) ω - X t ω| else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h : (t : ℕ∞) < τ ω <;> simp [a, h]
      _ ≤ v := ENNReal.sum_le_tsum (Finset.range m)
  have hext : ENNReal.ofReal |X 0 ω - stoppedProcess X τ m ω| ≤ v := by
    have h := ENNReal.ofReal_le_ofReal htriangle
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => ha t)] at h
    exact h.trans hpartial
  have hreal := ENNReal.toReal_mono hV hext
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

/-- Actual stopped residuals are dominated and converge in integral on canonical
finite-clock slices, without initial, terminal or runtime moment assumptions. -/
theorem adapted_firstHit_stoppedResidual_dominated_on_clockSlice
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (k : ℝ) (c M : ℝ≥0)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t + 1) ω - X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    let V := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
      ENNReal.ofReal |X (t + 1) ω - X t ω| else 0
    let A := {ω | μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω ≤ (M : ℝ≥0∞)}
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    let B := fun ω => X 0 ω - Y ω
    (∀ m ω, V ω ≠ ∞ → |X 0 ω - stoppedProcess X T m ω| ≤ (V ω).toReal) ∧
    (∀ m, Integrable (X 0 - stoppedProcess X T m) (μ.restrict A)) ∧
    Integrable B (μ.restrict A) ∧
    Filter.Tendsto (fun m => ∫ ω in A, X 0 ω - stoppedProcess X T m ω ∂μ)
      Filter.atTop (nhds (∫ ω in A, B ω ∂μ)) := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  let V := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
    ENNReal.ofReal |X (t + 1) ω - X t ω| else 0
  let A := {ω | μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω ≤ (M : ℝ≥0∞)}
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  let B := fun ω => X 0 ω - Y ω
  let D : ℕ → Ω → ℝ := fun m => X 0 - stoppedProcess X T m
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hlocal := adapted_firstHit_variation_integrable_on_clockSlice μ ℱ X hX k c M hstep
  have hTfinite : ∀ᵐ ω ∂μ.restrict A, T ω ≠ ⊤ := hlocal.2.2.1
  have hVne : ∀ᵐ ω ∂μ.restrict A, V ω ≠ ∞ := hlocal.2.2.2.1
  have hVInt : Integrable (fun ω => (V ω).toReal) (μ.restrict A) := hlocal.2.2.2.2
  have hpoint : ∀ m ω, V ω ≠ ∞ → |X 0 ω - stoppedProcess X T m ω| ≤ (V ω).toReal := by
    intro m ω hv
    exact stoppedResidual_abs_le_variation X T m ω hv
  have hDmeas (m : ℕ) : Measurable (D m) :=
    ((hX 0).measurable.mono (ℱ.le 0) le_rfl).sub
      (((hX.stoppedProcess_of_discrete hT) m).measurable.mono (ℱ.le m) le_rfl)
  have hBmeas : Measurable B :=
    ((hX 0).measurable.mono (ℱ.le 0) le_rfl).sub (firstHit_terminal_measurable ℱ X hX k)
  have hbound (m : ℕ) : ∀ᵐ ω ∂μ.restrict A, ‖D m ω‖ ≤ (V ω).toReal := by
    filter_upwards [hVne] with ω hv
    simpa only [D, Pi.sub_apply, Real.norm_eq_abs] using hpoint m ω hv
  have hDInt (m : ℕ) : Integrable (D m) (μ.restrict A) :=
    hVInt.mono' (hDmeas m).aestronglyMeasurable.restrict (hbound m)
  have hstable (ω : Ω) (ht : T ω ≠ ⊤) : ∀ᶠ m : ℕ in Filter.atTop, D m ω = B ω := by
    filter_upwards [Filter.eventually_ge_atTop (T ω).untopA] with m hm
    have hle : T ω ≤ (m : WithTop ℕ) := by
      lift T ω to ℕ using ht with n hn
      change n ≤ m at hm
      exact WithTop.coe_le_coe.mpr hm
    change X 0 ω - stoppedProcess X T m ω = X 0 ω - (if T ω = ⊤ then k else X (T ω).untopA ω)
    rw [if_neg ht]
    exact congrArg (fun z : ℝ => X 0 ω - z)
      (stoppedProcess_eq_of_ge (u := X) (τ := T) (i := m) (ω := ω) hle)
  have hBbound : ∀ᵐ ω ∂μ.restrict A, ‖B ω‖ ≤ (V ω).toReal := by
    filter_upwards [hTfinite, hVne] with ω ht hv
    obtain ⟨m, hm⟩ := Filter.Eventually.exists (hstable ω ht)
    have hd : |D m ω| ≤ (V ω).toReal := hpoint m ω hv
    simpa only [hm, Real.norm_eq_abs] using hd
  have hBInt : Integrable B (μ.restrict A) := hVInt.mono' hBmeas.aestronglyMeasurable.restrict hBbound
  have hlim : ∀ᵐ ω ∂μ.restrict A, Filter.Tendsto (fun m => D m ω) Filter.atTop (nhds (B ω)) := by
    filter_upwards [hTfinite] with ω ht
    exact tendsto_const_nhds.congr' (Filter.Eventually.mono (hstable ω ht) (fun _ h => h.symm))
  refine ⟨hpoint, hDInt, hBInt, ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun ω => (V ω).toReal)
    (fun m => (hDmeas m).aestronglyMeasurable.restrict) hVInt hbound hlim

private theorem predictable_signedStep_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (t : ℕ) (c : ℝ≥0)
    (habs : ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    Integrable (({ω : Ω | (t : ℕ∞) < τ ω}).indicator (X t-X (t+1))) μ := by
  classical
  let S : Set Ω := {ω | (t : ℕ∞) < τ ω}
  let J : Ω → ℝ := S.indicator (X t-X (t+1))
  let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal |X (t+1) ω-X t ω|
  have hS : MeasurableSet[ℱ t] S := hτ.measurableSet_gt t
  have hSm : MeasurableSet S := ℱ.le t _ hS
  have hXm (n : ℕ) : Measurable (X n) := (hX n).measurable.mono (ℱ.le n) le_rfl
  have hJm : Measurable J := ((hXm t).sub (hXm (t+1))).indicator hSm
  have hfun : (fun ω => ENNReal.ofReal |J ω|) = S.indicator f := by
    funext ω
    by_cases hs : ω ∈ S <;> simp [J, f, hs, abs_sub_comm]
  have hmeasure : μ S ≤ (1 : ℝ≥0∞) := by
    simpa using (measure_mono (Set.subset_univ S) : μ S ≤ μ Set.univ)
  have hfinite : (∫⁻ ω, ENNReal.ofReal |J ω| ∂μ) < ∞ := by
    calc
      _ = ∫⁻ ω in S, f ω ∂μ := by rw [hfun, lintegral_indicator hSm]
      _ = ∫⁻ ω in S, μ⁻[f | ℱ t] ω ∂μ := (setLIntegral_condLExp (ℱ.le t) μ f hS).symm
      _ ≤ ∫⁻ _ω in S, (c : ℝ≥0∞) ∂μ := setLIntegral_mono_ae' hSm habs
      _ = (c : ℝ≥0∞)*μ S := setLIntegral_const S (c : ℝ≥0∞)
      _ ≤ (c : ℝ≥0∞) := by simpa only [mul_one] using mul_le_mul_right hmeasure (c : ℝ≥0∞)
      _ < ∞ := ENNReal.coe_lt_top
  refine ⟨hJm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_norm J).2
  simpa only [Real.norm_eq_abs] using hfinite

/-- The source absolute-step hypothesis derives integrability of actual masked
steps and makes their finite stopped signed-drift inequality well-defined. -/
theorem adapted_firstHit_maskedSteps_integrable_and_finiteDrift
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (k : ℝ) (c : ℝ≥0) (δ : ℝ)
    (habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    let J : ℕ → Ω → ℝ := fun t =>
      ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
    (∀ t, Integrable (J t) μ) ∧
    ((∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | ℱ t] ω ≤ δ) →
      ∀ m, ∀ᵐ ω ∂μ, μ[X 0-stoppedProcess X T m | ℱ 0] ω ≤
        δ * μ[stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) T m | ℱ 0] ω) := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iic k) 0
  let S : ℕ → Set Ω := fun t => {ω | (t : WithTop ℕ) < T ω}
  let J : ℕ → Ω → ℝ := fun t => (S t).indicator (X t-X (t+1))
  let I : ℕ → Ω → ℝ := fun t => (S t).indicator (fun _ => (1 : ℝ))
  let C : ℕ → Ω → ℝ := fun m => stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) T m
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hS (t : ℕ) : MeasurableSet[ℱ t] (S t) := hT.measurableSet_gt t
  have hJInt (t : ℕ) : Integrable (J t) μ :=
    predictable_signedStep_integrable μ ℱ X hX T hT t c (habs t)
  have hIInt (t : ℕ) : Integrable (I t) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le t _ (hS t))
  refine ⟨hJInt, ?_⟩
  intro hupper
  have hmasked (t : ℕ) : μ[J t | ℱ t] ≤ᵐ[μ] fun ω => δ * I t ω := by
    have hself : (S t).indicator (J t) = J t := by
      funext ω
      by_cases hs : ω ∈ S t <;> simp [J, hs]
    have hm := condExp_indicator (hJInt t) (hS t)
    rw [hself] at hm
    filter_upwards [hm, hupper t] with ω hmω hu
    by_cases hs : ω ∈ S t
    · simpa only [I, Set.indicator_of_mem hs, mul_one] using hu hs
    · have hz : μ[J t | ℱ t] ω = 0 := by simpa only [Set.indicator_of_notMem hs] using hmω
      simp only [I, Set.indicator_of_notMem hs, mul_zero, hz, le_refl]
  have hscale (t : ℕ) : μ[(fun ω => δ * I t ω) | ℱ 0] =ᵐ[μ] fun ω => δ * μ[I t | ℱ 0] ω := by
    have hl : δ • I t = (fun ω => δ * I t ω) := by funext ω; exact smul_eq_mul δ (I t ω)
    have hr : δ • μ[I t | ℱ 0] = (fun ω => δ * μ[I t | ℱ 0] ω) := by
      funext ω
      exact smul_eq_mul δ (μ[I t | ℱ 0] ω)
    simpa only [hl, hr] using (condExp_smul (μ := μ) δ (I t) (ℱ 0))
  have hterm (t : ℕ) : ∀ᵐ ω ∂μ, μ[J t | ℱ 0] ω ≤ δ * μ[I t | ℱ 0] ω := by
    have hm := condExp_mono (m := ℱ 0)
      (integrable_condExp : Integrable (μ[J t | ℱ t]) μ) ((hIInt t).const_mul δ) (hmasked t)
    have ht := ℱ.condExp_condExp (μ := μ) (J t) (Nat.zero_le t)
    filter_upwards [hm, ht, hscale t] with ω hmω htω hsω
    calc
      μ[J t | ℱ 0] ω = μ[μ[J t | ℱ t] | ℱ 0] ω := htω.symm
      _ ≤ μ[(fun ω => δ * I t ω) | ℱ 0] ω := hmω
      _ = δ * μ[I t | ℱ 0] ω := hsω
  intro m
  have hDsum : X 0-stoppedProcess X T m = ∑ t ∈ Finset.range m, J t := by
    convert stoppedDrop_eq_finiteSum X T m using 1
    rfl
  have hCsum : C m = ∑ t ∈ Finset.range m, I t := by
    convert stoppedClock_eq_finiteSum T m using 1
    rfl
  have hd : μ[X 0-stoppedProcess X T m | ℱ 0] =ᵐ[μ] ∑ t ∈ Finset.range m, μ[J t | ℱ 0] := by
    rw [hDsum]
    exact condExp_finsetSum (fun t _ => hJInt t) (ℱ 0)
  have hc : μ[C m | ℱ 0] =ᵐ[μ] ∑ t ∈ Finset.range m, μ[I t | ℱ 0] := by
    rw [hCsum]
    exact condExp_finsetSum (fun t _ => hIInt t) (ℱ 0)
  have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range m, μ[J t | ℱ 0] ω ≤ δ * μ[I t | ℱ 0] ω :=
    (Filter.eventually_all_finset (Finset.range m)).2 (fun t _ => hterm t)
  filter_upwards [hd, hc, hall] with ω hdω hcω hω
  change μ[X 0-stoppedProcess X T m | ℱ 0] ω ≤ δ * μ[C m | ℱ 0] ω
  rw [hdω, hcω]
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_le_sum (fun t ht => hω t ht)

/-- Extended T9 lower bound for the actual first hit and overshoot budget.
Masked signed drift is genuinely defined; no moment assumption is introduced. -/
theorem adapted_firstHit_conditionalRuntime_ge_extendedBudget
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (k : ℝ) (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | ℱ t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    let J : ℕ → Ω → ℝ := fun t =>
      ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    let B := fun ω => X 0 ω-Y ω
    (∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | ℱ t] ω ≤ δ) →
    ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ 0] ω ≤
      ENNReal.ofReal δ * μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω := by
  classical
  dsimp only
  intro hupper
  let T := hittingAfter X (Set.Iic k) 0
  let J : ℕ → Ω → ℝ := fun t => ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  let B : Ω → ℝ := fun ω => X 0 ω-Y ω
  let R : Ω → ℝ≥0∞ := fun ω => ENat.toENNReal (T ω)
  let V : Ω → ℝ≥0∞ := fun ω => ∑' t : ℕ, if (t : WithTop ℕ) < T ω then
    ENNReal.ofReal |X (t+1) ω-X t ω| else 0
  let D : ℕ → Ω → ℝ := fun m => X 0-stoppedProcess X T m
  let C : ℕ → Ω → ℝ := fun m => stoppedProcess (fun (t : ℕ) (_ : Ω) => (t : ℝ)) T m
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hTmeas : Measurable T := by
    apply measurable_of_Iic
    intro a
    cases a with
    | top => simp
    | coe n => exact ℱ.le n _ (hT n)
  have hRmeas : Measurable R :=
    (measurable_of_countable (fun t : WithTop ℕ => ENat.toENNReal t)).comp hTmeas
  have hXm (t : ℕ) : Measurable (X t) := (hX t).measurable.mono (ℱ.le t) le_rfl
  have hVmeas : Measurable V := by
    apply Measurable.tsum
    intro t
    exact (((hXm (t+1)).sub (hXm t)).abs.ennreal_ofReal).piecewise
      (ℱ.le t _ (hT.measurableSet_gt t)) measurable_const
  have hDmeas (m : ℕ) : Measurable (D m) := (hXm 0).sub
    (((hX.stoppedProcess_of_discrete hT) m).measurable.mono (ℱ.le m) le_rfl)
  have hBmeas : Measurable B := (hXm 0).sub (firstHit_terminal_measurable ℱ X hX k)
  have hBnonneg : ∀ ω, 0 ≤ B ω := (firstHit_terminal_envelope X k).1
  have hdata := adapted_firstHit_maskedSteps_integrable_and_finiteDrift μ ℱ X hX k c δ habs
  have hJInt (t : ℕ) : Integrable (J t) μ := hdata.1 t
  have hfinite (m : ℕ) : ∀ᵐ ω ∂μ, μ[D m | ℱ 0] ω ≤ δ * μ[C m | ℱ 0] ω := hdata.2 hupper m
  have hDInt (m : ℕ) : Integrable (D m) μ := by
    have heq : D m = ∑ t ∈ Finset.range m, J t := by
      convert stoppedDrop_eq_finiteSum X T m using 1
      rfl
    rw [heq]
    exact integrable_finsetSum' (Finset.range m) (fun t _ => hJInt t)
  have hCInt (m : ℕ) : Integrable (C m) μ :=
    integrable_stoppedProcess hT (fun t => integrable_const (t : ℝ)) m
  have hvariation : ∀ᵐ ω ∂μ, μ⁻[V | ℱ 0] ω ≤ (c : ℝ≥0∞) * μ⁻[R | ℱ 0] ω :=
    adapted_firstHit_conditionalAbsoluteVariation_le_clock μ ℱ X hX k c habs
  have hstable (ω : Ω) (ht : T ω ≠ ⊤) : ∀ᶠ m : ℕ in Filter.atTop, D m ω = B ω := by
    filter_upwards [Filter.eventually_ge_atTop (T ω).untopA] with m hm
    have hle : T ω ≤ (m : WithTop ℕ) := by
      lift T ω to ℕ using ht with n hn
      change n ≤ m at hm
      exact WithTop.coe_le_coe.mpr hm
    change X 0 ω-stoppedProcess X T m ω = X 0 ω-(if T ω = ⊤ then k else X (T ω).untopA ω)
    rw [if_neg ht]
    exact congrArg (fun z : ℝ => X 0 ω-z)
      (stoppedProcess_eq_of_ge (u := X) (τ := T) (i := m) (ω := ω) hle)
  have hC_le (m : ℕ) (ω : Ω) (ht : T ω ≠ ⊤) : C m ω ≤ (R ω).toReal := by
    change ((min (m : WithTop ℕ) (T ω)).untopA : ℝ) ≤ (ENat.toENNReal (T ω)).toReal
    lift T ω to ℕ using ht with n hn
    change ((min (m : WithTop ℕ) (n : WithTop ℕ)).untopA : ℝ) ≤ (n : ℝ≥0∞).toReal
    rw [ENNReal.toReal_natCast]
    by_cases hm : m ≤ n
    · rw [min_eq_left (show (m : WithTop ℕ) ≤ (n : WithTop ℕ) from WithTop.coe_le_coe.mpr hm)]
      change (m : ℝ) ≤ (n : ℝ)
      exact_mod_cast hm
    · have hnm : n ≤ m := Nat.le_of_lt (lt_of_not_ge hm)
      rw [min_eq_right (show (n : WithTop ℕ) ≤ (m : WithTop ℕ) from WithTop.coe_le_coe.mpr hnm)]
      exact le_rfl
  have hset (s : Set Ω) (hs : MeasurableSet[ℱ 0] s) :
      (∫⁻ ω in s, ENNReal.ofReal (B ω) ∂μ) ≤ ENNReal.ofReal δ * (∫⁻ ω in s, R ω ∂μ) := by
    have hsm : MeasurableSet s := ℱ.le 0 _ hs
    by_cases hRtop : (∫⁻ ω in s, R ω ∂μ) = ∞
    · rw [hRtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne']
      exact le_top
    · have hRF : (∫⁻ ω in s, R ω ∂μ) < ∞ := lt_top_iff_ne_top.mpr hRtop
      have hVB : (∫⁻ ω in s, V ω ∂μ) ≤ (c : ℝ≥0∞) * (∫⁻ ω in s, R ω ∂μ) := by
        calc
          _ = ∫⁻ ω in s, μ⁻[V | ℱ 0] ω ∂μ := (setLIntegral_condLExp (ℱ.le 0) μ V hs).symm
          _ ≤ ∫⁻ ω in s, (c : ℝ≥0∞) * μ⁻[R | ℱ 0] ω ∂μ :=
            setLIntegral_mono_ae' hsm (hvariation.mono (fun _ h _ => h))
          _ = (c : ℝ≥0∞) * (∫⁻ ω in s, μ⁻[R | ℱ 0] ω ∂μ) := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          _ = _ := by rw [setLIntegral_condLExp (ℱ.le 0) μ R hs]
      have hVF : (∫⁻ ω in s, V ω ∂μ) < ∞ := hVB.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hRF)
      have hRne : ∀ᵐ ω ∂μ.restrict s, R ω ≠ ∞ :=
        (ae_lt_top' hRmeas.aemeasurable.restrict hRtop).mono (fun _ h => h.ne)
      have hTfinite : ∀ᵐ ω ∂μ.restrict s, T ω ≠ ⊤ := by
        filter_upwards [hRne] with ω hr
        intro ht
        exact hr (by dsimp only [R]; rw [ht]; rfl)
      have hVne : ∀ᵐ ω ∂μ.restrict s, V ω ≠ ∞ :=
        (ae_lt_top' hVmeas.aemeasurable.restrict hVF.ne).mono (fun _ h => h.ne)
      have hVInt : Integrable (fun ω => (V ω).toReal) (μ.restrict s) :=
        integrable_toReal_of_lintegral_ne_top hVmeas.aemeasurable.restrict hVF.ne
      have hRInt : Integrable (fun ω => (R ω).toReal) (μ.restrict s) :=
        integrable_toReal_of_lintegral_ne_top hRmeas.aemeasurable.restrict hRtop
      have hbound (m : ℕ) : ∀ᵐ ω ∂μ.restrict s, ‖D m ω‖ ≤ (V ω).toReal := by
        filter_upwards [hVne] with ω hv
        change |X 0 ω-stoppedProcess X T m ω| ≤ (V ω).toReal
        exact stoppedResidual_abs_le_variation X T m ω hv
      have hBbound : ∀ᵐ ω ∂μ.restrict s, ‖B ω‖ ≤ (V ω).toReal := by
        filter_upwards [hTfinite, hVne] with ω ht hv
        obtain ⟨m, hm⟩ := Filter.Eventually.exists (hstable ω ht)
        have hd : |D m ω| ≤ (V ω).toReal := stoppedResidual_abs_le_variation X T m ω hv
        simpa only [hm, Real.norm_eq_abs] using hd
      have hBInt : Integrable B (μ.restrict s) := hVInt.mono' hBmeas.aestronglyMeasurable.restrict hBbound
      have hlim : ∀ᵐ ω ∂μ.restrict s, Filter.Tendsto (fun m => D m ω) Filter.atTop (nhds (B ω)) := by
        filter_upwards [hTfinite] with ω ht
        exact tendsto_const_nhds.congr' (Filter.Eventually.mono (hstable ω ht) (fun _ h => h.symm))
      have hconv : Filter.Tendsto (fun m => ∫ ω in s, D m ω ∂μ) Filter.atTop
          (nhds (∫ ω in s, B ω ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun ω => (V ω).toReal)
          (fun m => (hDmeas m).aestronglyMeasurable.restrict) hVInt hbound hlim
      have hfiniteSet (m : ℕ) : (∫ ω in s, D m ω ∂μ) ≤ δ * (∫ ω in s, C m ω ∂μ) := by
        have h := integral_mono_ae
          (integrable_condExp.restrict : Integrable (μ[D m | ℱ 0]) (μ.restrict s))
          (((integrable_condExp : Integrable (μ[C m | ℱ 0]) μ).const_mul δ).restrict)
          (ae_restrict_of_ae (hfinite m))
        rw [integral_const_mul, setIntegral_condExp (ℱ.le 0) (hDInt m) hs,
          setIntegral_condExp (ℱ.le 0) (hCInt m) hs] at h
        exact h
      have hclockMean (m : ℕ) : (∫ ω in s, C m ω ∂μ) ≤ ∫ ω in s, (R ω).toReal ∂μ :=
        integral_mono_ae (hCInt m).restrict hRInt (hTfinite.mono (fun ω ht => hC_le m ω ht))
      have hmean : (∫ ω in s, B ω ∂μ) ≤ δ * (∫ ω in s, (R ω).toReal ∂μ) :=
        le_of_tendsto hconv (Filter.Eventually.of_forall (fun m =>
          (hfiniteSet m).trans (mul_le_mul_of_nonneg_left (hclockMean m) hδ.le)))
      calc
        _ = ENNReal.ofReal (∫ ω in s, B ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hBInt (Filter.Eventually.of_forall hBnonneg)).symm
        _ ≤ ENNReal.ofReal (δ * (∫ ω in s, (R ω).toReal ∂μ)) := ENNReal.ofReal_le_ofReal hmean
        _ = ENNReal.ofReal δ * ENNReal.ofReal (∫ ω in s, (R ω).toReal ∂μ) := ENNReal.ofReal_mul hδ.le
        _ = ENNReal.ofReal δ * (∫⁻ ω in s, R ω ∂μ) := by
          rw [integral_toReal hRmeas.aemeasurable.restrict
            (hRne.mono (fun _ h => lt_top_iff_ne_top.mpr h)), ENNReal.ofReal_toReal hRtop]
  apply ae_le_of_ae_le_trim
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ.trim (ℱ.le 0))
    (measurable_condLExp (ℱ 0) μ (fun ω => ENNReal.ofReal (B ω)))
  intro s hs _
  rw [setLIntegral_condLExp_trim (ℱ.le 0) μ _ hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_condLExp_trim (ℱ.le 0) μ R hs]
  exact hset s hs

/-- Piecewise logarithmic potential retaining values below a positive strict
stopping threshold, including overshoots. -/
noncomputable def thresholdLogPotential (a x : ℝ) : ℝ := by
  classical
  exact if x ≤ a then x/a else 1+Real.log (x/a)

private theorem thresholdLogPotential_le_linear {a : ℝ} (ha : 0 < a) (x : ℝ) :
    thresholdLogPotential a x ≤ x/a := by
  classical
  unfold thresholdLogPotential
  split_ifs with hx
  · exact le_rfl
  · have hxp : 0 < x := lt_trans ha (lt_of_not_ge hx)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hxp ha)
    linarith

private theorem thresholdLogPotential_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) (hx0 : 0 ≤ x) :
    0 ≤ thresholdLogPotential a x := by
  classical
  unfold thresholdLogPotential
  split_ifs with hx
  · exact div_nonneg hx0 ha.le
  · have hr : 1 ≤ x/a := by
      apply (le_div_iff₀ ha).2
      simpa only [one_mul] using (lt_of_not_ge hx).le
    have hl := Real.log_nonneg hr
    linarith

private theorem thresholdLogPotential_support {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    thresholdLogPotential a y ≤ thresholdLogPotential a x+(y-x)/max a x := by
  classical
  by_cases hx : x ≤ a
  · calc
      thresholdLogPotential a y ≤ y/a := thresholdLogPotential_le_linear ha y
      _ = thresholdLogPotential a x+(y-x)/max a x := by
        rw [thresholdLogPotential,if_pos hx,max_eq_left hx]
        ring
  · have hax : a ≤ x := (lt_of_not_ge hx).le
    have hxp : 0 < x := ha.trans_le hax
    rw [max_eq_right hax]
    simp only [thresholdLogPotential,if_neg hx]
    by_cases hy : y ≤ a
    · rw [if_pos hy]
      have hlower : 1-a/x ≤ Real.log (x/a) := by
        simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hxp ha)
      have hprod : 0 ≤ (a-y)*(x-a) := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hax)
      have hsmall : (y-a)/a ≤ (y-a)/x := by
        apply (div_le_div_iff₀ ha hxp).2
        nlinarith only [hprod]
      have hyrepr : y/a = 1+(y-a)/a := by field_simp [ha.ne']; ring
      have hdrepr : (y-x)/x = (y-a)/x+a/x-1 := by field_simp [hxp.ne']; ring
      rw [hyrepr,hdrepr]
      linarith only [hsmall,hlower]
    · rw [if_neg hy]
      have hyp : 0 < y := lt_trans ha (lt_of_not_ge hy)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
      have heq : Real.log (y/x) = Real.log (y/a)-Real.log (x/a) := by
        rw [Real.log_div hyp.ne' hxp.ne',Real.log_div hyp.ne' ha.ne',Real.log_div hxp.ne' ha.ne']
        ring
      rw [heq] at hlog
      have hdrepr : (y-x)/x = y/x-1 := by field_simp [hxp.ne']
      rw [hdrepr]
      linarith only [hlog]

private theorem thresholdLogPotential_spec (a : ℝ) (ha : 0 < a) :
    (∀ x, 0 ≤ x → 0 ≤ thresholdLogPotential a x) ∧
    (∀ x, |thresholdLogPotential a x| ≤ |x|/a) ∧
    (∀ x y, thresholdLogPotential a y ≤ thresholdLogPotential a x+(y-x)/max a x) ∧
    ConcaveOn ℝ Set.univ (thresholdLogPotential a) ∧ Continuous (thresholdLogPotential a) := by
  classical
  have hgrowth (x : ℝ) : |thresholdLogPotential a x| ≤ |x|/a := by
    by_cases hx : x ≤ a
    · simp only [thresholdLogPotential,if_pos hx,abs_div,abs_of_pos ha,le_refl]
    · have hx0 : 0 ≤ x := ha.le.trans (lt_of_not_ge hx).le
      rw [abs_of_nonneg (thresholdLogPotential_nonneg ha x hx0),abs_of_nonneg hx0]
      exact thresholdLogPotential_le_linear ha x
  have hconc : ConcaveOn ℝ Set.univ (thresholdLogPotential a) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy p q hp hq hpq
    simp only [smul_eq_mul]
    let z : ℝ := p*x+q*y
    have hpx := mul_le_mul_of_nonneg_left (thresholdLogPotential_support ha z x) hp
    have hqy := mul_le_mul_of_nonneg_left (thresholdLogPotential_support ha z y) hq
    calc
      p*thresholdLogPotential a x+q*thresholdLogPotential a y ≤
          p*(thresholdLogPotential a z+(x-z)/max a z)+q*(thresholdLogPotential a z+(y-z)/max a z) :=
        add_le_add hpx hqy
      _ = (p+q)*thresholdLogPotential a z+(p*x+q*y-(p+q)*z)/max a z := by ring
      _ = thresholdLogPotential a (p*x+q*y) := by rw [hpq]; simp [z]
  have hcont : Continuous (thresholdLogPotential a) := by
    simpa only [continuousOn_univ] using (ConcaveOn.continuousOn isOpen_univ hconc)
  exact ⟨thresholdLogPotential_nonneg ha,hgrowth,thresholdLogPotential_support ha,hconc,hcont⟩

/-- Source T10 strict-threshold multiplicative-drift upper bound on the actual
history-adapted clock, with no terminal or runtime moment assumption. -/
theorem adapted_strictFirstHit_multiplicative_conditionalRuntime_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (hstart : ∀ᵐ ω ∂μ, a ≤ X 0 ω)
    (hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ hittingAfter X (Set.Iio a) 0 ω → 0 ≤ X t ω)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        δ*X t ω ≤ X t ω-μ[X (t+1) | ℱ t] ω) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal δ*
      μ⁻[fun ω => ENat.toENNReal (hittingAfter X (Set.Iio a) 0 ω) | ℱ 0] ω ≤
        ENNReal.ofReal (1+Real.log (X 0 ω/a)) := by
  classical
  let T := hittingAfter X (Set.Iio a) 0
  let g := thresholdLogPotential a
  let Z : ℕ → Ω → ℝ := fun t => g ∘ X t
  have hspec := thresholdLogPotential_spec a ha
  have hconc : ConcaveOn ℝ Set.univ g := hspec.2.2.2.1
  have hcont : Continuous g := hspec.2.2.2.2
  have hZ : StronglyAdapted ℱ Z := fun t =>
    hcont.comp_stronglyMeasurable (hX t)
  have hZInt (t : ℕ) : Integrable (Z t) μ := by
    apply ((hInt t).abs.div_const a).mono'
      ((hZ t).measurable.mono (ℱ.le t) le_rfl).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs,Z,Function.comp_apply,g] using hspec.2.1 (X t ω))
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  have hZstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      δ ≤ Z t ω-μ[Z (t+1) | ℱ t] ω := by
    intro t
    have hjensen := ConcaveOn.condExp_map_le_univ (ℱ.le t) hconc hcont.upperSemicontinuous
      (hInt (t+1)) (hZInt (t+1))
    filter_upwards [hjensen,hstep t] with ω hj hs ht
    have hax : a ≤ X t ω := le_of_not_gt (fun hlt =>
      (not_le_of_gt ht) (hittingAfter_le_of_mem (Nat.zero_le t) hlt))
    have hxp : 0 < X t ω := ha.trans_le hax
    have hsupport := hspec.2.2.1 (X t ω) (μ[X (t+1) | ℱ t] ω)
    rw [max_eq_right hax] at hsupport
    have hrel : δ ≤ (X t ω-μ[X (t+1) | ℱ t] ω)/X t ω :=
      (le_div_iff₀ hxp).mpr (hs ht)
    have hsign : (μ[X (t+1) | ℱ t] ω-X t ω)/X t ω =
        -((X t ω-μ[X (t+1) | ℱ t] ω)/X t ω) := by ring
    rw [hsign] at hsupport
    change μ[Z (t+1) | ℱ t] ω ≤ g (μ[X (t+1) | ℱ t] ω) at hj
    change δ ≤ g (X t ω)-μ[Z (t+1) | ℱ t] ω
    change g (μ[X (t+1) | ℱ t] ω) ≤ g (X t ω)-
      (X t ω-μ[X (t+1) | ℱ t] ω)/X t ω at hsupport
    linarith only [hsupport,hrel,hj]
  let B : Ω → ℝ := Z 0
  have hB : ∀ᵐ ω ∂μ, 0 ≤ B ω := by
    filter_upwards [hstart] with ω hs
    exact hspec.1 (X 0 ω) (ha.le.trans hs)
  have hbudget (m : ℕ) : ∀ᵐ ω ∂μ, Z 0 ω-stoppedProcess Z T m ω ≤ B ω := by
    filter_upwards [ae_all_iff.2 hnonneg] with ω hn
    have hidx : ((min (m : WithTop ℕ) (T ω)).untopA : WithTop ℕ) ≤ T ω := by
      by_cases hm : (m : WithTop ℕ) ≤ T ω
      · rw [min_eq_left hm]
        exact hm
      · have hTm : T ω ≤ (m : WithTop ℕ) := (lt_of_not_ge hm).le
        rw [min_eq_right hTm]
        have ht : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hTm
        lift T ω to ℕ using ht with j hj
        exact le_rfl
    have hZnonneg : 0 ≤ stoppedProcess Z T m ω := hspec.1 _ (hn _ hidx)
    change Z 0 ω-stoppedProcess Z T m ω ≤ Z 0 ω
    linarith only [hZnonneg]
  have hraw := adapted_stopped_extendedBudget_upper μ ℱ Z hZ hZInt T hT δ hδ hZstep B hB hbudget
  have hBmeas : @Measurable Ω ENNReal (ℱ 0) _ (fun ω => ENNReal.ofReal (B ω)) :=
    (hZ 0).measurable.ennreal_ofReal
  rw [condLExp_eq_self (ℱ.le 0) μ hBmeas] at hraw
  filter_upwards [hraw,hstart] with ω hb hs
  have heq : g (X 0 ω) = 1+Real.log (X 0 ω/a) := by
    by_cases hx : X 0 ω ≤ a
    · have he : X 0 ω = a := le_antisymm hx hs
      simp [g,thresholdLogPotential,he,ha.ne']
    · simp [g,thresholdLogPotential,hx]
  change ENNReal.ofReal δ*μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω ≤
    ENNReal.ofReal (g (X 0 ω)) at hb
  rw [heq] at hb
  exact hb

private theorem antitone_primitive_support (f : ℝ → ℝ) (hf : Antitone f) (x y : ℝ) :
    (∫ t in 0..y, f t) ≤ (∫ t in 0..x, f t)+(y-x)*f x := by
  have hint (u v : ℝ) : IntervalIntegrable f volume u v := hf.intervalIntegrable
  have hdiff : (∫ t in 0..y, f t)-(∫ t in 0..x, f t) = ∫ t in x..y, f t :=
    intervalIntegral.integral_interval_sub_left (hint 0 y) (hint 0 x)
  have hbound : (∫ t in x..y, f t) ≤ (y-x)*f x := by
    by_cases hxy : x ≤ y
    · have hm := intervalIntegral.integral_mono_on hxy (hint x y)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f x) volume x y)
        (fun t ht => hf ht.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using hm
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hm := intervalIntegral.integral_mono_on hyx
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f x) volume y x) (hint y x)
        (fun t ht => hf ht.2)
      simp only [intervalIntegral.integral_const,smul_eq_mul] at hm
      rw [intervalIntegral.integral_symm y x]
      nlinarith only [hm]
  linarith only [hdiff,hbound]

/-- Reciprocal-integral potential for strict-threshold variable drift.
The reciprocal is extended constantly below the threshold. -/
noncomputable def thresholdIntegralPotential (a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (h (max a t))⁻¹

private theorem thresholdReciprocal_spec (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x) :
    (∀ t, 0 < (h (max a t))⁻¹) ∧ (∀ t, (h (max a t))⁻¹ ≤ (h a)⁻¹) ∧
    Antitone (fun t => (h (max a t))⁻¹) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    exact inv_pos.mpr (hpos (max a t) (le_max_left a t))
  · intro t
    have hh : h a ≤ h (max a t) := hmono (le_refl a) (le_max_left a t) (le_max_left a t)
    simpa only [one_div] using one_div_le_one_div_of_le (hpos a le_rfl) hh
  · intro x y hxy
    have hh : h (max a x) ≤ h (max a y) :=
      hmono (le_max_left a x) (le_max_left a y) (max_le_max_left a hxy)
    simpa only [one_div] using one_div_le_one_div_of_le (hpos (max a x) (le_max_left a x)) hh

private theorem thresholdIntegralPotential_spec (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x) :
    (∀ x, 0 ≤ x → 0 ≤ thresholdIntegralPotential a h x) ∧
    (∀ x, |thresholdIntegralPotential a h x| ≤ |x|/h a) ∧
    (∀ x y, thresholdIntegralPotential a h y ≤ thresholdIntegralPotential a h x+(y-x)/h (max a x)) ∧
    ConcaveOn ℝ Set.univ (thresholdIntegralPotential a h) ∧ Continuous (thresholdIntegralPotential a h) := by
  have hrec := thresholdReciprocal_spec a h hmono hpos
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ thresholdIntegralPotential a h x :=
    intervalIntegral.integral_nonneg_of_forall hx (fun t => (hrec.1 t).le)
  have hgrowth (x : ℝ) : |thresholdIntegralPotential a h x| ≤ |x|/h a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (f := fun t : ℝ => (h (max a t))⁻¹) (C := (h a)⁻¹)
      (fun t _ => by rw [Real.norm_eq_abs,abs_of_pos (hrec.1 t)]; exact hrec.2.1 t)
    simpa only [thresholdIntegralPotential,Real.norm_eq_abs,sub_zero,div_eq_mul_inv,mul_comm] using hh
  have hsupport (x y : ℝ) : thresholdIntegralPotential a h y ≤
      thresholdIntegralPotential a h x+(y-x)/h (max a x) := by
    simpa only [thresholdIntegralPotential,div_eq_mul_inv] using
      antitone_primitive_support (fun t => (h (max a t))⁻¹) hrec.2.2 x y
  have hconc : ConcaveOn ℝ Set.univ (thresholdIntegralPotential a h) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy p q hp hq hpq
    simp only [smul_eq_mul]
    let z : ℝ := p*x+q*y
    have hpx := mul_le_mul_of_nonneg_left (hsupport z x) hp
    have hqy := mul_le_mul_of_nonneg_left (hsupport z y) hq
    calc
      p*thresholdIntegralPotential a h x+q*thresholdIntegralPotential a h y ≤
          p*(thresholdIntegralPotential a h z+(x-z)/h (max a z))+
            q*(thresholdIntegralPotential a h z+(y-z)/h (max a z)) := add_le_add hpx hqy
      _ = (p+q)*thresholdIntegralPotential a h z+(p*x+q*y-(p+q)*z)/h (max a z) := by ring
      _ = thresholdIntegralPotential a h (p*x+q*y) := by rw [hpq]; simp [z]
  have hcont : Continuous (thresholdIntegralPotential a h) := by
    simpa only [continuousOn_univ] using (ConcaveOn.continuousOn isOpen_univ hconc)
  exact ⟨hnonneg,hgrowth,hsupport,hconc,hcont⟩

private theorem thresholdIntegralPotential_source_left (a : ℝ) (h : ℝ → ℝ) (ha : 0 ≤ a)
    (x : ℝ) (hx : x ≤ a) : thresholdIntegralPotential a h x = x/h a := by
  unfold thresholdIntegralPotential
  calc
    (∫ t in (0 : ℝ)..x, (h (max a t))⁻¹) = ∫ _t in (0 : ℝ)..x, (h a)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htmax : t ≤ max (0 : ℝ) x := ht.2
      have hta : t ≤ a := htmax.trans (max_le ha hx)
      change (h (max a t))⁻¹ = (h a)⁻¹
      rw [max_eq_left hta]
    _ = x/h a := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero,smul_eq_mul,div_eq_mul_inv]

private theorem thresholdIntegralPotential_source_right (a : ℝ) (h : ℝ → ℝ) (ha : 0 ≤ a)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (x : ℝ) (hax : a ≤ x) :
    thresholdIntegralPotential a h x = a/h a+∫ t in a..x, 1/h t := by
  let f : ℝ → ℝ := fun t => (h (max a t))⁻¹
  have hrec := thresholdReciprocal_spec a h hmono hpos
  have hint (u v : ℝ) : IntervalIntegrable f volume u v := hrec.2.2.intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a x)
  have hzeroa : (∫ t in (0 : ℝ)..a, f t) = a/h a := by
    change thresholdIntegralPotential a h a = a/h a
    exact thresholdIntegralPotential_source_left a h ha a le_rfl
  have haxIntegral : (∫ t in a..x, f t) = ∫ t in a..x, 1/h t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hta : a ≤ t := by
      have htmin : min a x ≤ t := ht.1
      simpa only [min_eq_left hax] using htmin
    simp only [f,max_eq_right hta,one_div]
  calc
    thresholdIntegralPotential a h x = (∫ t in (0 : ℝ)..a, f t)+(∫ t in a..x, f t) := hadd.symm
    _ = a/h a+∫ t in a..x, 1/h t := by rw [hzeroa,haxIntegral]

private theorem strictVariable_transformed_data
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        h (X t ω) ≤ X t ω-μ[X (t+1) | ℱ t] ω) :
    let T := hittingAfter X (Set.Iio a) 0
    let Z : ℕ → Ω → ℝ := fun t => thresholdIntegralPotential a h ∘ X t
    StronglyAdapted ℱ Z ∧ (∀ t, Integrable (Z t) μ) ∧
      (∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
        1 ≤ Z t ω-μ[Z (t+1) | ℱ t] ω) := by
  classical
  let T := hittingAfter X (Set.Iio a) 0
  let g := thresholdIntegralPotential a h
  let Z : ℕ → Ω → ℝ := fun t => g ∘ X t
  have hspec := thresholdIntegralPotential_spec a h hmono hpos
  have hconc : ConcaveOn ℝ Set.univ g := hspec.2.2.2.1
  have hcont : Continuous g := hspec.2.2.2.2
  have hZ : StronglyAdapted ℱ Z := fun t =>
    hcont.comp_stronglyMeasurable (hX t)
  have hZInt (t : ℕ) : Integrable (Z t) μ := by
    apply ((hInt t).abs.div_const (h a)).mono'
      ((hZ t).measurable.mono (ℱ.le t) le_rfl).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs,Z,Function.comp_apply,g] using hspec.2.1 (X t ω))
  have hZstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω →
      1 ≤ Z t ω-μ[Z (t+1) | ℱ t] ω := by
    intro t
    have hjensen := ConcaveOn.condExp_map_le_univ (ℱ.le t) hconc hcont.upperSemicontinuous
      (hInt (t+1)) (hZInt (t+1))
    filter_upwards [hjensen,hstep t] with ω hj hs ht
    have hax : a ≤ X t ω := le_of_not_gt (fun hlt =>
      (not_le_of_gt ht) (hittingAfter_le_of_mem (Nat.zero_le t) hlt))
    have hxp : 0 < h (X t ω) := hpos _ hax
    have hsupport := hspec.2.2.1 (X t ω) (μ[X (t+1) | ℱ t] ω)
    rw [max_eq_right hax] at hsupport
    have hrel : 1 ≤ (X t ω-μ[X (t+1) | ℱ t] ω)/h (X t ω) :=
      (le_div_iff₀ hxp).mpr (by simpa only [one_mul] using hs ht)
    have hsign : (μ[X (t+1) | ℱ t] ω-X t ω)/h (X t ω) =
        -((X t ω-μ[X (t+1) | ℱ t] ω)/h (X t ω)) := by ring
    rw [hsign] at hsupport
    change μ[Z (t+1) | ℱ t] ω ≤ g (μ[X (t+1) | ℱ t] ω) at hj
    change 1 ≤ g (X t ω)-μ[Z (t+1) | ℱ t] ω
    change g (μ[X (t+1) | ℱ t] ω) ≤ g (X t ω)-
      (X t ω-μ[X (t+1) | ℱ t] ω)/h (X t ω) at hsupport
    linarith only [hsupport,hrel,hj]
  exact ⟨hZ,hZInt,hZstep⟩

/-- Source T11 variable-drift bound for the actual strict first hit,with
positive monotone drift function and explicit fixed-time coordinate integrability. -/
theorem adapted_strictFirstHit_variable_conditionalRuntime_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hInt : ∀ t, Integrable (X t) μ)
    (a : ℝ) (ha : 0 ≤ a) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (hstart : ∀ᵐ ω ∂μ, a ≤ X 0 ω)
    (hnonneg : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ hittingAfter X (Set.Iio a) 0 ω → 0 ≤ X t ω)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        h (X t ω) ≤ X t ω-μ[X (t+1) | ℱ t] ω) :
    ∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (hittingAfter X (Set.Iio a) 0 ω) | ℱ 0] ω ≤
      ENNReal.ofReal (a/h a+∫ z in a..X 0 ω, 1/h z) := by
  classical
  let T := hittingAfter X (Set.Iio a) 0
  let g := thresholdIntegralPotential a h
  let Z : ℕ → Ω → ℝ := fun t => g ∘ X t
  have hspec := thresholdIntegralPotential_spec a h hmono hpos
  obtain ⟨hZ,hZInt,hZstep⟩ := strictVariable_transformed_data μ ℱ X hX hInt a h hmono hpos hstep
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  let B : Ω → ℝ := Z 0
  have hB : ∀ᵐ ω ∂μ, 0 ≤ B ω := by
    filter_upwards [hstart] with ω hs
    exact hspec.1 (X 0 ω) (ha.trans hs)
  have hbudget (m : ℕ) : ∀ᵐ ω ∂μ, Z 0 ω-stoppedProcess Z T m ω ≤ B ω := by
    filter_upwards [ae_all_iff.2 hnonneg] with ω hn
    have hidx : ((min (m : WithTop ℕ) (T ω)).untopA : WithTop ℕ) ≤ T ω := by
      by_cases hm : (m : WithTop ℕ) ≤ T ω
      · rw [min_eq_left hm]
        exact hm
      · have hTm : T ω ≤ (m : WithTop ℕ) := (lt_of_not_ge hm).le
        rw [min_eq_right hTm]
        have ht : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hTm
        lift T ω to ℕ using ht with j hj
        exact le_rfl
    have hZnonneg : 0 ≤ stoppedProcess Z T m ω := hspec.1 _ (hn _ hidx)
    change Z 0 ω-stoppedProcess Z T m ω ≤ Z 0 ω
    linarith only [hZnonneg]
  have hraw := adapted_stopped_extendedBudget_upper μ ℱ Z hZ hZInt T hT 1 (by norm_num) hZstep B hB hbudget
  have hBmeas : @Measurable Ω ENNReal (ℱ 0) _ (fun ω => ENNReal.ofReal (B ω)) :=
    (hZ 0).measurable.ennreal_ofReal
  rw [condLExp_eq_self (ℱ.le 0) μ hBmeas] at hraw
  filter_upwards [hraw,hstart] with ω hb hs
  have heq : g (X 0 ω) = a/h a+∫ z in a..X 0 ω, 1/h z :=
    thresholdIntegralPotential_source_right a h ha hmono hpos (X 0 ω) hs
  change ENNReal.ofReal (1 : ℝ)*μ⁻[fun ω => ENat.toENNReal (T ω) | ℱ 0] ω ≤
    ENNReal.ofReal (g (X 0 ω)) at hb
  rw [heq] at hb
  simpa only [ENNReal.ofReal_one,one_mul] using hb


private theorem thresholdIntegralPotential_monotone (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x) :
    Monotone (thresholdIntegralPotential a h) := by
  let f : ℝ → ℝ := fun t => (h (max a t))⁻¹
  have hrec := thresholdReciprocal_spec a h hmono hpos
  have hint (u v : ℝ) : IntervalIntegrable f volume u v := hrec.2.2.intervalIntegrable
  intro x y hxy
  have hdiff := intervalIntegral.integral_interval_sub_left (hint 0 y) (hint 0 x)
  have hn : 0 ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_nonneg_of_forall hxy (fun t => (hrec.1 t).le)
  change (∫ t in (0 : ℝ)..x, f t) ≤ ∫ t in (0 : ℝ)..y, f t
  linarith only [hdiff,hn]

private theorem thresholdIntegralPotential_gap_source (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (x u : ℝ) (hax : a ≤ x) (hua : u ≤ a) :
    thresholdIntegralPotential a h x-thresholdIntegralPotential a h u =
      (a-u)/h a+∫ t in a..x, 1/h t := by
  let f : ℝ → ℝ := fun t => (h (max a t))⁻¹
  have hrec := thresholdReciprocal_spec a h hmono hpos
  have hint (v w : ℝ) : IntervalIntegrable f volume v w := hrec.2.2.intervalIntegrable
  have hdiff := intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 u)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint u a) (hint a x)
  have hleft : (∫ t in u..a, f t) = (a-u)/h a := by
    calc
      _ = ∫ _t in u..a, (h a)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hta : t ≤ a := by
          have hm : t ≤ max u a := ht.2
          simpa only [max_eq_right hua] using hm
        change (h (max a t))⁻¹ = (h a)⁻¹
        rw [max_eq_left hta]
      _ = (a-u)/h a := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul,div_eq_mul_inv]
  have hright : (∫ t in a..x, f t) = ∫ t in a..x, 1/h t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hta : a ≤ t := by
      have hm : min a x ≤ t := ht.1
      simpa only [min_eq_left hax] using hm
    simp only [f,max_eq_right hta,one_div]
  change (∫ t in (0 : ℝ)..x, f t)-(∫ t in (0 : ℝ)..u, f t) = _
  rw [hdiff,← hsplit,hleft,hright]

private theorem strictFirstHit_terminal_envelope {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) :
    let T := hittingAfter X (Set.Iio a) 0
    let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
    (∀ ω, Y ω ≤ a) ∧ ∀ m ω, Y ω ≤ stoppedProcess X T m ω := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iio a) 0
  let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
  have hYle (ω : Ω) : Y ω ≤ a := by
    by_cases ht : T ω = ⊤
    · simp [Y,ht]
    · have hm : X (T ω).untopA ω < a := hittingAfter_mem_set_of_ne_top ht
      simpa only [Y,if_neg ht] using hm.le
  have hdom (m : ℕ) (ω : Ω) : Y ω ≤ stoppedProcess X T m ω := by
    by_cases hm : (m : WithTop ℕ) < T ω
    · have hx : a ≤ X m ω := le_of_not_gt (notMem_of_lt_hittingAfter hm (Nat.zero_le m))
      rw [stoppedProcess_eq_of_le (u := X) (τ := T) (i := m) (ω := ω) hm.le]
      exact (hYle ω).trans hx
    · have hTm : T ω ≤ (m : WithTop ℕ) := le_of_not_gt hm
      have ht : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hTm
      change (if T ω = ⊤ then a else X (T ω).untopA ω) ≤ stoppedProcess X T m ω
      rw [if_neg ht]
      exact (stoppedProcess_eq_of_ge (u := X) (τ := T) (i := m) (ω := ω) hTm).ge
  exact ⟨hYle,hdom⟩

/-- Actual overshoot-aware variable-drift upper bound with arbitrary real threshold.
The terminal budget is derived from the actual strict first hit; no terminal
moment, path nonnegativity or path monotonicity is assumed. -/
theorem adapted_strictFirstHit_variable_conditionalRuntime_overshoot
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (hInt : ∀ t, Integrable (X t) μ)
    (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (hstart : ∀ᵐ ω ∂μ, a ≤ X 0 ω)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        h (X t ω) ≤ X t ω-μ[X (t+1) | F t] ω) :
    let T := hittingAfter X (Set.Iio a) 0
    let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
    ∀ᵐ ω ∂μ, μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω ≤
      μ⁻[fun ω => ENNReal.ofReal ((a-Y ω)/h a+∫ z in a..X 0 ω, 1/h z) | F 0] ω := by
  classical
  dsimp only
  let T := hittingAfter X (Set.Iio a) 0
  let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
  let g := thresholdIntegralPotential a h
  let Z : ℕ → Ω → ℝ := fun t => g ∘ X t
  let B : Ω → ℝ := fun ω => g (X 0 ω)-g (Y ω)
  obtain ⟨hZ,hZInt,hZstep⟩ := strictVariable_transformed_data μ F X hX hInt a h hmono hpos hstep
  have hT : IsStoppingTime F T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  have henv := strictFirstHit_terminal_envelope X a
  have hgmono : Monotone g := thresholdIntegralPotential_monotone a h hmono hpos
  have hB : ∀ᵐ ω ∂μ, 0 ≤ B ω := by
    filter_upwards [hstart] with ω hx
    exact sub_nonneg.mpr (hgmono ((henv.1 ω).trans hx))
  have hbudget (m : ℕ) : ∀ᵐ ω ∂μ, Z 0 ω-stoppedProcess Z T m ω ≤ B ω := by
    exact Filter.Eventually.of_forall (fun ω => by
      have hy : g (Y ω) ≤ stoppedProcess Z T m ω := by
        change g (Y ω) ≤ g (stoppedProcess X T m ω)
        exact hgmono (henv.2 m ω)
      change g (X 0 ω)-stoppedProcess Z T m ω ≤ g (X 0 ω)-g (Y ω)
      linarith only [hy])
  have hraw := adapted_stopped_extendedBudget_upper μ F Z hZ hZInt T hT
    1 (by norm_num) hZstep B hB hbudget
  have hrewrite : (fun ω => ENNReal.ofReal (B ω)) =ᵐ[μ]
      (fun ω => ENNReal.ofReal ((a-Y ω)/h a+∫ z in a..X 0 ω, 1/h z)) := by
    filter_upwards [hstart] with ω hx
    apply congrArg ENNReal.ofReal
    exact thresholdIntegralPotential_gap_source a h hmono hpos (X 0 ω) (Y ω) hx (henv.1 ω)
  have hce := condLExp_congr_ae (mΩ := F 0) hrewrite
  filter_upwards [hraw,hce] with ω hr he
  rw [ENNReal.ofReal_one,one_mul,he] at hr
  exact hr

/-- Ordinary source T13 counterpart under explicit terminal integrability.
Finite mean runtime,almost-sure hitting and runtime integrability are conclusions. -/
theorem adapted_strictFirstHit_variable_conditionalRuntime_residual
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (hInt : ∀ t, Integrable (X t) μ)
    (a : ℝ) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Ici a)) (hpos : ∀ x, a ≤ x → 0 < h x)
    (hstart : ∀ᵐ ω ∂μ, a ≤ X 0 ω)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        h (X t ω) ≤ X t ω-μ[X (t+1) | F t] ω) :
    let T := hittingAfter X (Set.Iio a) 0
    let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
    Integrable Y μ →
      (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
        (a-μ[Y | F 0] ω)/h a+∫ z in a..X 0 ω, 1/h z := by
  classical
  dsimp only
  intro hYInt
  let T := hittingAfter X (Set.Iio a) 0
  let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
  let g := thresholdIntegralPotential a h
  let A : Ω → ℝ := fun ω => g (X 0 ω)-g a+a/h a
  let B : Ω → ℝ := fun ω => A ω-Y ω/h a
  let R : Ω → ℝ≥0∞ := fun ω => ENat.toENNReal (T ω)
  let Z : Ω → ℝ := fun ω => ((T ω).untopA : ℝ)
  have hspec := thresholdIntegralPotential_spec a h hmono hpos
  have hcont : Continuous g := hspec.2.2.2.2
  obtain ⟨hW,hWInt,hWstep⟩ := strictVariable_transformed_data μ F X hX hInt a h hmono hpos hstep
  have hA : StronglyMeasurable[F 0] A :=
    ((hcont.comp_stronglyMeasurable (hX 0)).sub stronglyMeasurable_const).add stronglyMeasurable_const
  have hAInt : Integrable A μ := ((hWInt 0).sub (integrable_const _)).add (integrable_const _)
  have hBInt : Integrable B μ := hAInt.sub (hYInt.div_const (h a))
  have henv := strictFirstHit_terminal_envelope X a
  have hAsource : A =ᵐ[μ] fun ω => a/h a+∫ z in a..X 0 ω, 1/h z := by
    filter_upwards [hstart] with ω hx
    have he := thresholdIntegralPotential_gap_source a h hmono hpos (X 0 ω) a hx le_rfl
    dsimp only [A,g]
    rw [he]
    ring
  have hBsource : B =ᵐ[μ] fun ω => (a-Y ω)/h a+∫ z in a..X 0 ω, 1/h z := by
    filter_upwards [hAsource] with ω he
    change A ω-Y ω/h a = _
    rw [he]
    ring
  have hBnonneg : ∀ᵐ ω ∂μ, 0 ≤ B ω := by
    filter_upwards [hstart,hBsource] with ω hx hb
    rw [hb,← thresholdIntegralPotential_gap_source a h hmono hpos (X 0 ω) (Y ω) hx (henv.1 ω)]
    exact sub_nonneg.mpr (thresholdIntegralPotential_monotone a h hmono hpos ((henv.1 ω).trans hx))
  have hT : IsStoppingTime F T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  have hTmeas : Measurable T := by
    apply measurable_of_Iic
    intro b
    cases b with
    | top => simp
    | coe n => exact F.le n _ (hT n)
  have hRmeas : Measurable R :=
    (measurable_of_countable (fun t : WithTop ℕ => ENat.toENNReal t)).comp hTmeas
  have hbudgetFinite : (∫⁻ ω, ENNReal.ofReal (B ω) ∂μ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hBInt hBnonneg]
    exact ENNReal.ofReal_ne_top
  have hmain : ∀ᵐ ω ∂μ, μ⁻[R | F 0] ω ≤ μ⁻[fun ω => ENNReal.ofReal (B ω) | F 0] ω := by
    have hm := adapted_strictFirstHit_variable_conditionalRuntime_overshoot μ F X hX hInt a h hmono hpos hstart hstep
    have he := condLExp_congr_ae (mΩ := F 0) (hBsource.fun_comp ENNReal.ofReal)
    filter_upwards [hm,he] with ω hm he
    exact hm.trans_eq he.symm
  have hineq : (∫⁻ ω, R ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ := by
    have hi := lintegral_mono_ae hmain
    rw [lintegral_condLExp (F.le 0),lintegral_condLExp (F.le 0)] at hi
    exact hi
  have hfinite : (∫⁻ ω, R ω ∂μ) < ∞ := lt_of_le_of_lt hineq (lt_top_iff_ne_top.mpr hbudgetFinite)
  have hRne : ∀ᵐ ω ∂μ, R ω ≠ ∞ :=
    (ae_lt_top' hRmeas.aemeasurable hfinite.ne).mono (fun _ h => h.ne)
  have hTfinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
    filter_upwards [hRne] with ω hr
    intro ht
    exact hr (by dsimp only [R]; rw [ht]; rfl)
  have hZR : Z =ᵐ[μ] fun ω => (R ω).toReal := by
    filter_upwards [hTfinite] with ω ht
    change ((T ω).untopA : ℝ) = (ENat.toENNReal (T ω)).toReal
    lift T ω to ℕ using ht with n hn
    change (n : ℝ) = (n : ℝ≥0∞).toReal
    exact (ENNReal.toReal_natCast n).symm
  have hZInt : Integrable Z μ :=
    ((integrable_toReal_iff hRmeas.aemeasurable hRne).2 hfinite.ne).congr hZR.symm
  have hclockCond : (fun ω => (μ⁻[R | F 0] ω).toReal) =ᵐ[μ] μ[Z | F 0] :=
    (toReal_condLExp (F 0) hRmeas.aemeasurable hfinite.ne).trans (condExp_congr_ae hZR).symm
  have hbudgetCond : μ⁻[fun ω => ENNReal.ofReal (B ω) | F 0] =ᵐ[μ]
      fun ω => ENNReal.ofReal (μ[B | F 0] ω) := condLExp_ofReal (F 0) hBInt hBnonneg
  have hbudgetCondNonneg : ∀ᵐ ω ∂μ, 0 ≤ μ[B | F 0] ω := condExp_nonneg hBnonneg
  have hYdiv : μ[fun ω => Y ω/h a | F 0] =ᵐ[μ] fun ω => μ[Y | F 0] ω/h a := by
    have hs := condExp_smul (μ := μ) (h a)⁻¹ Y (F 0)
    change μ[fun ω => (h a)⁻¹*Y ω | F 0] =ᵐ[μ] fun ω => (h a)⁻¹*μ[Y | F 0] ω at hs
    simpa only [div_eq_mul_inv,mul_comm] using hs
  have hres : μ[B | F 0] =ᵐ[μ] fun ω => (a-μ[Y | F 0] ω)/h a+∫ z in a..X 0 ω, 1/h z := by
    have hs := condExp_sub hAInt (hYInt.div_const (h a)) (F 0)
    rw [condExp_of_stronglyMeasurable (F.le 0) hA hAInt] at hs
    filter_upwards [hs,hYdiv,hAsource] with ω hs hd ha
    change μ[B | F 0] ω = A ω-μ[fun ω => Y ω/h a | F 0] ω at hs
    rw [hs,hd,ha]
    ring
  refine ⟨hfinite,hTfinite,hZInt,?_⟩
  filter_upwards [hmain,hclockCond,hbudgetCond,hbudgetCondNonneg,hres] with ω hm hc hb hbn hr
  have hright : μ⁻[fun ω => ENNReal.ofReal (B ω) | F 0] ω ≠ ∞ := by
    rw [hb]
    exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright hm
  rw [hc,hb,ENNReal.toReal_ofReal hbn,hr] at hreal
  exact hreal


/-- P07 C1 for an actual nonnegative attainable domain with an isolated target.
The source infimum gap, actual non-strict clock, terminal integrability and
finite runtime are handled explicitly; no terminal moment is assumed. -/
theorem adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (hInt : ∀ t, Integrable (X t) μ)
    (D : Set ℝ) (hDnonneg : ∀ x ∈ D, 0 ≤ x)
    (hD : ∀ t ω, X t ω ∈ D) (k : ℝ) (hk : k ∈ D)
    (hgap : k < sInf (D ∩ Set.Ioi k))
    (hstart : ∀ᵐ ω ∂μ, sInf (D ∩ Set.Ioi k) ≤ X 0 ω)
    (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        δ * X t ω ≤ X t ω-μ[X (t+1) | F t] ω) :
    let a := sInf (D ∩ Set.Ioi k)
    let T := hittingAfter X (Set.Iic k) 0
    let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
        (1-μ[Y | F 0] ω/a+Real.log (X 0 ω/a))/δ := by
  classical
  let a := sInf (D ∩ Set.Ioi k)
  have ha : 0 < a := lt_of_le_of_lt (hDnonneg k hk) hgap
  have hiff (t : ℕ) (ω : Ω) : X t ω < a ↔ X t ω ≤ k := by
    constructor
    · intro hx
      by_contra hn
      have hm : X t ω ∈ D ∩ Set.Ioi k := ⟨hD t ω,lt_of_not_ge hn⟩
      have hb : BddBelow (D ∩ Set.Ioi k) := ⟨k,fun _ hx => hx.2.le⟩
      exact (not_le_of_gt hx) (csInf_le hb hm)
    · intro hx
      exact hx.trans_lt hgap
  have hclock : hittingAfter X (Set.Iio a) 0 = hittingAfter X (Set.Iic k) 0 := by
    funext ω
    simp only [hittingAfter,Set.mem_Iio,Set.mem_Iic,hiff]
  let T := hittingAfter X (Set.Iio a) 0
  let Y := fun ω => if T ω = ⊤ then a else X (T ω).untopA ω
  have hT : IsStoppingTime F T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  have hstop : Measurable (stoppedValue X T) :=
    (measurable_stoppedValue hX.isStronglyProgressive_of_discrete hT).mono hT.measurableSpace_le le_rfl
  have hYmeas : Measurable Y := measurable_const.piecewise hT.measurableSet_eq_top hstop
  have hYnonneg (ω : Ω) : 0 ≤ Y ω := by
    dsimp only [Y]
    split_ifs
    · exact ha.le
    · exact hDnonneg _ (hD _ _)
  have hYInt : Integrable Y μ := by
    apply (integrable_const a).mono' hYmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hYnonneg ω)]
      exact (strictFirstHit_terminal_envelope X a).1 ω)
  have hmono : MonotoneOn (fun x : ℝ => δ*x) (Set.Ici a) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left hxy hδ.le
  have hpos : ∀ x, a ≤ x → 0 < δ*x := fun x hx => mul_pos hδ (ha.trans_le hx)
  have hstep' : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iio a) 0 ω →
        δ*X t ω ≤ X t ω-μ[X (t+1) | F t] ω := by
    simpa only [hclock] using hstep
  have hr := adapted_strictFirstHit_variable_conditionalRuntime_residual μ F X hX hInt
    a (fun x => δ*x) hmono hpos hstart hstep' hYInt
  have hint (x : ℝ) (hx : a ≤ x) :
      (∫ z in a..x, 1/(δ*z)) = Real.log (x/a)/δ := by
    simp_rw [one_div,mul_inv_rev]
    rw [intervalIntegral.integral_mul_const,integral_inv_of_pos ha (ha.trans_le hx)]
    rfl
  dsimp only at hr ⊢
  rw [← hclock]
  refine ⟨hr.1,hr.2.1,hr.2.2.1,?_⟩
  filter_upwards [hr.2.2.2,hstart] with ω hb hx
  have hi := hint (X 0 ω) hx
  rw [hi] at hb
  change μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
    (1-μ[Y | F 0] ω/a+Real.log (X 0 ω/a))/δ
  convert hb using 1
  field_simp
  ring


/-- P07 C1 for every positive attainable-domain infimum,including gapless
targets. The exact non-strict clock is transported through the logarithmic
potential;terminal and runtime integrability are conclusions. -/
theorem adapted_attainableFirstHit_multiplicative_conditionalRuntime_residual_of_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (hInt : ∀ t, Integrable (X t) μ)
    (D : Set ℝ) (hDnonneg : ∀ x ∈ D, 0 ≤ x)
    (hD : ∀ t ω, X t ω ∈ D) (k : ℝ) (hk : k ∈ D)
    (ha : 0 < sInf (D ∩ Set.Ioi k))
    (hstart : ∀ᵐ ω ∂μ, sInf (D ∩ Set.Ioi k) ≤ X 0 ω)
    (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        δ * X t ω ≤ X t ω-μ[X (t+1) | F t] ω) :
    let a := sInf (D ∩ Set.Ioi k)
    let T := hittingAfter X (Set.Iic k) 0
    let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧
      Integrable (fun ω => ((T ω).untopA : ℝ)) μ ∧
      ∀ᵐ ω ∂μ, μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
        (1-μ[Y | F 0] ω/a+Real.log (X 0 ω/a))/δ := by
  classical
  let a := sInf (D ∩ Set.Ioi k)
  have hne : (D ∩ Set.Ioi k).Nonempty := by
    by_contra hn
    have he : D ∩ Set.Ioi k = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hz : a = 0 := by simp [a,he]
    exact ha.ne' hz
  have hka : k ≤ a := le_csInf hne (fun _ hx => hx.2.le)
  have hk0 : 0 ≤ k := hDnonneg k hk
  let g := thresholdLogPotential a
  let Z : ℕ → Ω → ℝ := fun t => g ∘ X t
  let T := hittingAfter X (Set.Iic k) 0
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  have hiff (x : ℝ) : g x ≤ k/a ↔ x ≤ k := by
    by_cases hx : x ≤ a
    · simp only [g,thresholdLogPotential,if_pos hx]
      exact div_le_div_iff_of_pos_right ha
    · have hg : 1 < g x := by
        have hl : 0 < Real.log (x/a) := Real.log_pos ((one_lt_div ha).mpr (lt_of_not_ge hx))
        simp only [g,thresholdLogPotential,if_neg hx]
        linarith only [hl]
      have hθ : k/a ≤ 1 := (div_le_one ha).mpr hka
      constructor
      · intro hb
        exact False.elim ((not_le_of_gt hg) (hb.trans hθ))
      · intro hb
        exact False.elim (hx (hb.trans hka))
  have hclock : hittingAfter Z (Set.Iic (k/a)) 0 = T := by
    funext ω
    simp only [hittingAfter,Z,Function.comp_apply,Set.mem_Iic,hiff,T]
  have hspec := thresholdLogPotential_spec a ha
  have hconc : ConcaveOn ℝ Set.univ g := hspec.2.2.2.1
  have hcont : Continuous g := hspec.2.2.2.2
  have hZ : StronglyAdapted F Z := fun t => hcont.comp_stronglyMeasurable (hX t)
  have hZInt (t : ℕ) : Integrable (Z t) μ := by
    apply ((hInt t).abs.div_const a).mono'
      ((hZ t).measurable.mono (F.le t) le_rfl).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs,Z,Function.comp_apply,g] using hspec.2.1 (X t ω))
  have hZstep : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter Z (Set.Iic (k/a)) 0 ω →
        δ ≤ Z t ω-μ[Z (t+1) | F t] ω := by
    rw [hclock]
    intro t
    have hjensen := ConcaveOn.condExp_map_le_univ (F.le t) hconc hcont.upperSemicontinuous
      (hInt (t+1)) (hZInt (t+1))
    filter_upwards [hjensen,hstep t] with ω hj hs ht
    have hxk : k < X t ω := lt_of_not_ge (notMem_of_lt_hittingAfter ht (Nat.zero_le t))
    have hb : BddBelow (D ∩ Set.Ioi k) := ⟨k,fun _ hx => hx.2.le⟩
    have hax : a ≤ X t ω := csInf_le hb ⟨hD t ω,hxk⟩
    have hxp : 0 < X t ω := ha.trans_le hax
    have hsupport := hspec.2.2.1 (X t ω) (μ[X (t+1) | F t] ω)
    rw [max_eq_right hax] at hsupport
    have hrel : δ ≤ (X t ω-μ[X (t+1) | F t] ω)/X t ω :=
      (le_div_iff₀ hxp).mpr (hs ht)
    have hsign : (μ[X (t+1) | F t] ω-X t ω)/X t ω =
        -((X t ω-μ[X (t+1) | F t] ω)/X t ω) := by ring
    rw [hsign] at hsupport
    change μ[Z (t+1) | F t] ω ≤ g (μ[X (t+1) | F t] ω) at hj
    change δ ≤ g (X t ω)-μ[Z (t+1) | F t] ω
    change g (μ[X (t+1) | F t] ω) ≤ g (X t ω)-
      (X t ω-μ[X (t+1) | F t] ω)/X t ω at hsupport
    linarith only [hsupport,hrel,hj]
  have hYle (ω : Ω) : Y ω ≤ k := by
    by_cases ht : T ω = ⊤
    · simp only [Y,if_pos ht,le_refl]
    · have hm : X (T ω).untopA ω ≤ k := hittingAfter_mem_set_of_ne_top ht
      simpa only [Y,if_neg ht] using hm
  have hYnonneg (ω : Ω) : 0 ≤ Y ω := by
    dsimp only [Y]
    split_ifs
    · exact hk0
    · exact hDnonneg _ (hD _ _)
  have hYInt : Integrable Y μ := by
    apply (integrable_const k).mono' (firstHit_terminal_measurable F X hX k).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hYnonneg ω)]
      exact hYle ω)
  have hQ : (fun ω => if T ω = ⊤ then k/a else Z (T ω).untopA ω) =
      fun ω => Y ω/a := by
    funext ω
    change (if T ω = ⊤ then k/a else g (X (T ω).untopA ω)) =
      (if T ω = ⊤ then k else X (T ω).untopA ω)/a
    by_cases ht : T ω = ⊤
    · simp only [if_pos ht]
    · rw [if_neg ht,if_neg ht]
      have hm : X (T ω).untopA ω ≤ k := hittingAfter_mem_set_of_ne_top ht
      exact if_pos (hm.trans hka)
  have hQInt : Integrable (fun ω => if hittingAfter Z (Set.Iic (k/a)) 0 ω = ⊤ then k/a
      else Z (hittingAfter Z (Set.Iic (k/a)) 0 ω).untopA ω) μ := by
    rw [hclock,hQ]
    exact hYInt.div_const a
  have hr := adapted_firstHit_conditionalRuntime_le_residual μ F Z hZ hZInt (k/a) δ hδ hZstep hQInt
  dsimp only at hr ⊢
  rw [hclock,hQ] at hr
  have hYdiv : μ[fun ω => Y ω/a | F 0] =ᵐ[μ] fun ω => μ[Y | F 0] ω/a := by
    have hs := condExp_smul (μ := μ) a⁻¹ Y (F 0)
    change μ[fun ω => a⁻¹*Y ω | F 0] =ᵐ[μ] fun ω => a⁻¹*μ[Y | F 0] ω at hs
    simpa only [div_eq_mul_inv,mul_comm] using hs
  have hgstart (x : ℝ) (hx : a ≤ x) : g x = 1+Real.log (x/a) := by
    by_cases hxa : x ≤ a
    · have he : x = a := le_antisymm hxa hx
      rw [he]
      have hna : a ≠ 0 := ha.ne'
      simp [g,thresholdLogPotential,hna]
    · exact if_neg hxa
  refine ⟨hr.1,hr.2.1,hr.2.2.1,?_⟩
  filter_upwards [hr.2.2.2,hYdiv,hstart] with ω hb hd hx
  rw [hd] at hb
  change μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤
    (1-μ[Y | F 0] ω/a+Real.log (X 0 ω/a))/δ
  change μ[fun ω => ((T ω).untopA : ℝ) | F 0] ω ≤ (g (X 0 ω)-μ[Y | F 0] ω/a)/δ at hb
  rw [hgstart (X 0 ω) hx] at hb
  convert hb using 1
  ring

/-- Threshold-only source T9 lower bound for the actual first hit.
The conditional clock retains infinity;no coordinate,terminal or runtime moment
is assumed. Ordinary residual subtraction is a separate regularity question. -/
theorem adapted_firstHit_conditionalRuntime_ge_threshold
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : StronglyAdapted F X)
    (k : ℝ) (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (habs : ∀ (t : ℕ), ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) < hittingAfter X (Set.Iic k) 0 ω →
        μ⁻[fun ω => ENNReal.ofReal |X (t+1) ω-X t ω| | F t] ω ≤ (c : ℝ≥0∞)) :
    let T := hittingAfter X (Set.Iic k) 0
    let J : ℕ → Ω → ℝ := fun t =>
      ({ω | (t : WithTop ℕ) < T ω}).indicator (X t-X (t+1))
    (∀ (t : ℕ), ∀ᵐ ω ∂μ, (t : WithTop ℕ) < T ω → μ[J t | F t] ω ≤ δ) →
    ∀ᵐ ω ∂μ, ENNReal.ofReal (X 0 ω-k) ≤
      ENNReal.ofReal δ * μ⁻[fun ω => ENat.toENNReal (T ω) | F 0] ω := by
  classical
  dsimp only
  intro hupper
  let T := hittingAfter X (Set.Iic k) 0
  let Y := fun ω => if T ω = ⊤ then k else X (T ω).untopA ω
  have hY (ω : Ω) : Y ω ≤ k := by
    dsimp only [Y]
    split_ifs with ht
    · exact le_rfl
    · exact hittingAfter_mem_set_of_ne_top ht
  have hmono := condLExp_mono (mΩ := F 0) (P := μ)
    (Filter.Eventually.of_forall (fun ω => ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (hY ω) (X 0 ω))))
  have hself : μ⁻[fun ω => ENNReal.ofReal (X 0 ω-k) | F 0] =
      (fun ω => ENNReal.ofReal (X 0 ω-k)) :=
    condLExp_eq_self (F.le 0) μ (((hX 0).measurable.sub measurable_const).ennreal_ofReal)
  have hmain := adapted_firstHit_conditionalRuntime_ge_extendedBudget μ F X hX k c δ hδ habs hupper
  filter_upwards [hmono,hmain] with ω hm hb
  rw [hself] at hm
  exact hm.trans hb

end ECRuntime
