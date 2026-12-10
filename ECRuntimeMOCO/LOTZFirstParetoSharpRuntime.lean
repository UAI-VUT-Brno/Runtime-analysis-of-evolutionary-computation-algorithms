import ECRuntimeMOCO.LOTZFirstParetoStoppedDeficit
import ECRuntimeMOCO.LOTZUnseededFirstCanonicalRuntime

/-!
# M2-B4 -- sharp first-Pareto expected runtime of original SEMO

Pass A. Before its *first* Pareto point, the genuine archive remains a
singleton. On the stopped singleton-or-hit invariant, the function
  D(P) = 0 if P contains any Pareto point, otherwise n - maxLO(P)
is nonnegative and cannot increase on a supported SEMO transition. At a
pre-front singleton, a strict max-LO increase has aggregate transition
probability at least 1/n and forces D to decrease by at least one.
Summing ALL genuine transition contributions therefore gives drift >= 1/n.
Guard the potential outside the reachable stopped invariant, and transport
the additive-drift bound from an auxiliary absorbing target to the source
first-Pareto target via the existing certified closed-invariant theorem.
This proves the published *order* O(n²) for a singleton initialization;
the paper's exact constants, first-visit convention, and full-runtime
lower bound remain distinct source correspondence obligations.

Pass B: certified `lotz_firstPareto_stopped_singleton_closed`,
`lotz_firstPareto_singleton_strictMaxMass_ge`,
`lotz_firstParetoStoppedDeficit_mono_of_positive_transition`,
`ECRuntime.additiveDrift_runtimeSup_le`, `runtimeSup_eq_of_closed_invariant`.
UNVERIFIED candidate: requires HPC compilation/type/axiom gates.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

open scoped BigOperators

/-- The genuine first-front-stopped deficit, as a real drift potential. -/
noncomputable def lotzFirstParetoStoppedRealDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  (lotzFirstParetoStoppedDeficit population : Real)

/-- The strict max-LO event decreases the stopped deficit by at least one
before the first front hit, even when the next population hits the front. -/
theorem lotz_firstParetoStoppedDeficit_strict_max_decrease {n : Nat}
    (parent : ECRuntime.BitString n)
    (hpre : ({parent} : Finset (ECRuntime.BitString n)) ∉
      lotzFirstParetoTarget)
    (next : Finset (ECRuntime.BitString n))
    (hstrict : lotzMaxLeadingLevel ({parent} : Finset _) <
      lotzMaxLeadingLevel next) :
    lotzFirstParetoStoppedDeficit next + 1 ≤
      lotzFirstParetoStoppedDeficit ({parent} : Finset _) := by
  classical
  by_cases hnext : next ∈ lotzFirstParetoTarget
  · have hpos := lotz_firstParetoStoppedDeficit_pos_singleton parent hpre
    have hz := lotz_firstParetoStoppedDeficit_zero next hnext
    rw [hz]
    omega
  · have hmax := lotz_maxLeadingLevel_le_dim next
    have hparent := lotz_maxLeadingLevel_le_dim
      ({parent} : Finset (ECRuntime.BitString n))
    simp only [lotzFirstParetoStoppedDeficit, if_neg hpre, if_neg hnext,
      lotzFirstCanonicalDeficit]
    omega

/-- Actual finite-row expected stopped deficit decrease is at least 1/n
on each pre-Pareto singleton state. No independent waiting times. -/
theorem lotz_firstParetoStoppedRealDeficit_drift_ge_singleton {n : Nat}
    (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : ({parent} : Finset (ECRuntime.BitString n)) ∉
      lotzFirstParetoTarget) :
    (1 / (n : Real) : Real) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzFirstParetoStoppedRealDeficit ({parent} : Finset _) := by
  classical
  let P : Finset (ECRuntime.BitString n) := {parent}
  let T : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)) :=
    semoTotalTransition lotz
  let V : Finset (ECRuntime.BitString n) → Real :=
    lotzFirstParetoStoppedRealDeficit
  let progress : Finset (ECRuntime.BitString n) → Real :=
    fun next => if lotzMaxLeadingLevel P < lotzMaxLeadingLevel next
      then T P next else 0
  let contribution : Finset (ECRuntime.BitString n) → Real :=
    fun next => T P next * (V P - V next)
  have hterm (next : Finset (ECRuntime.BitString n)) :
      progress next ≤ contribution next := by
    by_cases hz : T P next = 0
    · simp [progress, contribution, hz]
    · have hinv : P.card = 1 ∨ P ∈ lotzFirstParetoTarget :=
        Or.inl (by simp [P])
      have hmono := lotz_firstParetoStoppedDeficit_mono_of_positive_transition
        P next hn hinv hz
      have hrealmono : V next ≤ V P := by
        dsimp [V, lotzFirstParetoStoppedRealDeficit]
        exact_mod_cast hmono
      have hnonneg := (semoTotalTransition_stochastic lotz).1 P next
      by_cases hstrict : lotzMaxLeadingLevel P < lotzMaxLeadingLevel next
      · have hgapNat := lotz_firstParetoStoppedDeficit_strict_max_decrease
          parent hpre next hstrict
        have hgap : (1 : Real) ≤ V P - V next := by
          have hcast : ((lotzFirstParetoStoppedDeficit next : Nat) : Real) + 1 ≤
              (lotzFirstParetoStoppedDeficit P : Real) := by
            exact_mod_cast hgapNat
          dsimp [V, lotzFirstParetoStoppedRealDeficit]
          linarith
        dsimp [progress, contribution]
        rw [if_pos hstrict]
        calc
          T P next = T P next * 1 := by ring
          _ ≤ T P next * (V P - V next) :=
            mul_le_mul_of_nonneg_left hgap hnonneg
      · dsimp [progress, contribution]
        rw [if_neg hstrict]
        exact mul_nonneg hnonneg (sub_nonneg.mpr hrealmono)
  have hsum : ECRuntime.driftAt T V P =
      ∑ next : Finset (ECRuntime.BitString n), contribution next :=
    driftAt_eq_sum_weighted_decrease T
      (semoTotalTransition_stochastic lotz) V P
  calc
    (1 / (n : Real) : Real) ≤ lotzFirstPhaseStrictMaxMass P :=
      lotz_firstPareto_singleton_strictMaxMass_ge parent hn hpre
    _ = ∑ next : Finset (ECRuntime.BitString n), progress next := rfl
    _ ≤ ∑ next : Finset (ECRuntime.BitString n), contribution next :=
      Finset.sum_le_sum (fun next _ => hterm next)
    _ = ECRuntime.driftAt T V P := hsum.symm

/-- The closed prefront-singleton or already-reached-front invariant. -/
def lotzFirstParetoStoppedValid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  population.card = 1 ∨ population ∈ lotzFirstParetoTarget

/-- Auxiliary target includes invalid states unreachable from a singleton. -/
def lotzFirstParetoResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {p | ¬ lotzFirstParetoStoppedValid p ∨ p ∈ lotzFirstParetoTarget}

/-- Zero guard outside the verified reachable stopped sector. -/
noncomputable def lotzFirstParetoGuardedDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzFirstParetoStoppedValid population then
    lotzFirstParetoStoppedRealDeficit population else 0

theorem lotzFirstParetoGuardedDeficit_nonneg {n : Nat}
    (p : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzFirstParetoGuardedDeficit p := by
  classical
  by_cases hv : lotzFirstParetoStoppedValid p
  · simp only [lotzFirstParetoGuardedDeficit, if_pos hv]
    unfold lotzFirstParetoStoppedRealDeficit
    exact Nat.cast_nonneg _
  · simp [lotzFirstParetoGuardedDeficit, hv]

theorem lotzFirstParetoGuardedDeficit_zero_on_target {n : Nat}
    (p : Finset (ECRuntime.BitString n))
    (htarget : p ∈ lotzFirstParetoResolvedOrInvalid) :
    lotzFirstParetoGuardedDeficit p = 0 := by
  classical
  change ¬ lotzFirstParetoStoppedValid p ∨
    p ∈ lotzFirstParetoTarget at htarget
  rcases htarget with hbad | hfront
  · simp [lotzFirstParetoGuardedDeficit, hbad]
  · have hz := lotz_firstParetoStoppedDeficit_zero p hfront
    by_cases hv : lotzFirstParetoStoppedValid p
    · simp [lotzFirstParetoGuardedDeficit, hv,
        lotzFirstParetoStoppedRealDeficit, hz]
    · simp [lotzFirstParetoGuardedDeficit, hv]

/-- Guarding does not affect the actual expected drift from a valid state. -/
theorem lotzFirstParetoGuardedDeficit_drift_eq {n : Nat}
    (hn : 0 < n) (p : Finset (ECRuntime.BitString n))
    (hv : lotzFirstParetoStoppedValid p) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzFirstParetoGuardedDeficit p =
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzFirstParetoStoppedRealDeficit p := by
  classical
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show lotzFirstParetoGuardedDeficit p =
    lotzFirstParetoStoppedRealDeficit p from
    (by simp [lotzFirstParetoGuardedDeficit, hv])]
  apply congrArg (fun z : Real => lotzFirstParetoStoppedRealDeficit p - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz p next = 0
  · simp [hz]
  · have hnext := lotz_firstPareto_stopped_singleton_closed p next hn hv hz
    have hvalid : lotzFirstParetoStoppedValid next := hnext
    rw [show lotzFirstParetoGuardedDeficit next =
      lotzFirstParetoStoppedRealDeficit next from
      (by simp only [lotzFirstParetoGuardedDeficit, if_pos hvalid])]

theorem lotzFirstParetoGuardedDeficit_drift_ge {n : Nat}
    (hn : 0 < n) (p : Finset (ECRuntime.BitString n))
    (houtside : p ∉ lotzFirstParetoResolvedOrInvalid) :
    (1 / (n : Real) : Real) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzFirstParetoGuardedDeficit p := by
  classical
  have hv : lotzFirstParetoStoppedValid p := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hnotfront : p ∉ lotzFirstParetoTarget := by
    intro hfront
    exact houtside (Or.inr hfront)
  obtain ⟨parent, hp⟩ := Finset.card_eq_one.mp (hv.resolve_right hnotfront)
  subst p
  rw [lotzFirstParetoGuardedDeficit_drift_eq hn {parent} (Or.inl (by simp))]
  exact lotz_firstParetoStoppedRealDeficit_drift_ge_singleton parent hn hnotfront

/-- Published sharp first-front phase: original LOTZ SEMO, from a single
initial individual, reaches *any* Pareto genotype in expected O(n²).
The bound is expressed through the certified finite-state drift runtime. -/
theorem lotzSEMO_firstPareto_runtimeSup_le_quadratic {n : Nat}
    (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFirstParetoTarget ({parent} : Finset _) ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (n : Real)) lotzFirstParetoStoppedRealDeficit
      ({parent} : Finset _)) := by
  classical
  have hq : (0 : Real) < 1 / (n : Real) := by
    have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
    exact one_div_pos.mpr hnreal
  have hbound := ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition lotz) lotzFirstParetoResolvedOrInvalid
    lotzFirstParetoGuardedDeficit (1 / (n : Real))
    (semoTotalTransition_stochastic lotz) hq
    lotzFirstParetoGuardedDeficit_nonneg
    lotzFirstParetoGuardedDeficit_zero_on_target
    (lotzFirstParetoGuardedDeficit_drift_ge hn)
    ({parent} : Finset (ECRuntime.BitString n))
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzFirstParetoStoppedValid q}) :
      (p ∈ lotzFirstParetoTarget ↔
        p ∈ lotzFirstParetoResolvedOrInvalid) := by
    change lotzFirstParetoStoppedValid p at hp
    change (p ∈ lotzFirstParetoTarget) ↔
      (¬ lotzFirstParetoStoppedValid p ∨ p ∈ lotzFirstParetoTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzFirstParetoStoppedValid q})
      (next : Finset (ECRuntime.BitString n))
      (hbad : next ∉ {q | lotzFirstParetoStoppedValid q}) :
      semoTotalTransition lotz p next = 0 := by
    change lotzFirstParetoStoppedValid p at hp
    change ¬ lotzFirstParetoStoppedValid next at hbad
    by_contra hnz
    exact hbad (lotz_firstPareto_stopped_singleton_closed p next hn hp hnz)
  have hstart : lotzFirstParetoStoppedValid
      ({parent} : Finset (ECRuntime.BitString n)) := Or.inl (by simp)
  have hsame := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzFirstParetoStoppedValid p}
    lotzFirstParetoTarget lotzFirstParetoResolvedOrInvalid
    hagrees hclosed ({parent} : Finset _) hstart
  have hbound_at_start :
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFirstParetoResolvedOrInvalid ({parent} : Finset _) ≤
      ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (n : Real)) lotzFirstParetoStoppedRealDeficit
        ({parent} : Finset _)) := by
    simpa only [ECRuntime.additiveDriftRuntime,
      lotzFirstParetoGuardedDeficit, if_pos hstart] using hbound
  exact (le_of_eq hsame).trans hbound_at_start

/-- Explicit dimension-only O(n²) first-front upper bound for real SEMO
starting from one genotype, not the weaker first-all-ones O(n³) estimate. -/
theorem lotzSEMO_firstPareto_runtimeSup_le_square {n : Nat}
    (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFirstParetoTarget ({parent} : Finset _) ≤
      ENNReal.ofReal ((n : Real) ^ 2) := by
  classical
  have hv : lotzFirstParetoStoppedRealDeficit
      ({parent} : Finset (ECRuntime.BitString n)) ≤ (n : Real) := by
    by_cases hfront : ({parent} : Finset (ECRuntime.BitString n)) ∈
        lotzFirstParetoTarget
    · simp [lotzFirstParetoStoppedRealDeficit,
        lotzFirstParetoStoppedDeficit, hfront]
    · unfold lotzFirstParetoStoppedRealDeficit
      simp only [lotzFirstParetoStoppedDeficit, if_neg hfront,
        lotzFirstCanonicalDeficit]
      have hnat : n - lotzMaxLeadingLevel
        ({parent} : Finset (ECRuntime.BitString n)) ≤ n := Nat.sub_le _ _
      exact_mod_cast hnat
  have hnreal : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg _
  have hnumeric :
      ECRuntime.additiveDriftRuntime (1 / (n : Real))
        lotzFirstParetoStoppedRealDeficit ({parent} : Finset _) ≤
      (n : Real) ^ 2 := by
    unfold ECRuntime.additiveDriftRuntime
    rw [one_div, inv_inv]
    have hmul := mul_le_mul_of_nonneg_left hv hnreal
    nlinarith
  exact (lotzSEMO_firstPareto_runtimeSup_le_quadratic hn parent).trans
    (ENNReal.ofReal_le_ofReal hnumeric)

end ECRuntimeMOCO
