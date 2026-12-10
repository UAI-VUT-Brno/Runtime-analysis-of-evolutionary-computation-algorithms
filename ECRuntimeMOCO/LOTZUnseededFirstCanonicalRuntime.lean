import ECRuntimeMOCO.LOTZUnseededMaxDeficit
import ECRuntimeMOCO.LOTZSeededPolynomialRuntime
import ECRuntimeMOCO.LOTZUnseededPopulationInvariant
import ECRuntimeMOCO.OneMinMaxConcreteDrift

/-!
# M2 / Proof 48: unseeded first-canonical expected hitting-time certificate

Pass A (mathematics). On nonempty, LeadingOnes-unique populations, let
D(P) = n - max{LeadingOnes(x) : x in P}. The certified transition theorem
says D never increases on a positive-probability transition. Until the
all-ones canonical endpoint has appeared, a next state with D dropping
by at least one receives actual transition mass at least
q = 1/(n(n+1)). Hence the whole stochastic drift of the *real* deficit
is at least q, by nonnegativity of all remaining choice contributions.
The invariant of nonemptiness and LeadingOnes uniqueness is closed under
positive-probability transitions. Guard D by zero on invalid states and
include those invalid states in the auxiliary target. Apply the certified
finite-state additive drift runtime theorem; closed-invariant runtime
transport removes those artificial targets for a valid starting state.
The resulting certificate concerns first access to allOnes, not the
full Pareto-front runtime or the paper's matching lower bound.

Pass B (Lean). Reuse the Mathlib finite sums and `Finset.single_le_sum`,
`driftAt_eq_sum_weighted_decrease`, `lotz_firstCanonicalDeficit_*`,
`lotzLeadingUnique_successor_of_positive_weight`, the actual SEMO
stochastic matrix, and `ECRuntime.additiveDrift_runtimeSup_le`.
This is a compiler-pending *critical-path* candidate, not a promotion.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The closed state invariant for the unseeded phase of actual LOTZ SEMO. -/
def lotzUnseededValid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  population.Nonempty ∧ lotzLeadingUnique population

/-- The original, unseeded first-canonical endpoint hitting target. -/
def lotzFirstCanonicalTarget {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ECRuntime.allOnes n ∈ population}

/-- The auxiliary drift target also contains unreachable invalid states. -/
def lotzFirstCanonicalResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ lotzUnseededValid population ∨
    population ∈ lotzFirstCanonicalTarget}

/-- The first-canonical deficit, viewed as a nonnegative real potential. -/
noncomputable def lotzFirstCanonicalRealDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  (lotzFirstCanonicalDeficit population : Real)

/-- Actual expected reduction in the deficit dominates the probability of
one certified strict-improvement transition, not just a specified choice. -/
theorem lotz_firstCanonicalRealDeficit_drift_ge_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hnotfinal : population ∉ lotzFirstCanonicalTarget) :
    (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzFirstCanonicalRealDeficit population := by
  classical
  have hmissing : ECRuntime.allOnes n ∉ population := hnotfinal
  obtain ⟨next0, hstrict, hmass⟩ :=
    lotz_firstCanonicalDeficit_uniform_strict_step
      population hn hvalid.1 hvalid.2 hmissing
  let T : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n)) :=
    semoTotalTransition lotz
  let V : Finset (ECRuntime.BitString n) → Real :=
    lotzFirstCanonicalRealDeficit
  let q : Real := 1 / (((n + 1 : Nat) : Real) * (n : Real))
  let contribution : Finset (ECRuntime.BitString n) → Real :=
    fun next => T population next * (V population - V next)
  have hterm_nonneg (next : Finset (ECRuntime.BitString n)) :
      0 ≤ contribution next := by
    dsimp [contribution]
    by_cases hz : T population next = 0
    · simp [hz]
    · have hm := lotz_firstCanonicalDeficit_mono_of_positive_transition
        population next hn hvalid.1 hz
      have hreal : V next ≤ V population := by
        dsimp [V, lotzFirstCanonicalRealDeficit]
        exact_mod_cast hm
      exact mul_nonneg ((semoTotalTransition_stochastic lotz).1 population next)
        (sub_nonneg.mpr hreal)
  have hgap : (1 : Real) ≤ V population - V next0 := by
    have hsucc := Nat.succ_le_of_lt hstrict
    have hcast : ((lotzFirstCanonicalDeficit next0 : Nat) : Real) + 1 ≤
        (lotzFirstCanonicalDeficit population : Real) := by
      exact_mod_cast hsucc
    dsimp [V, lotzFirstCanonicalRealDeficit]
    linarith
  have hchoice : q ≤ contribution next0 := by
    have hnonneg := (semoTotalTransition_stochastic lotz).1 population next0
    calc
      q ≤ T population next0 := hmass
      _ = T population next0 * 1 := by ring
      _ ≤ T population next0 * (V population - V next0) :=
        mul_le_mul_of_nonneg_left hgap hnonneg
      _ = contribution next0 := rfl
  have hsingle : contribution next0 ≤
      ∑ next : Finset (ECRuntime.BitString n), contribution next := by
    apply Finset.single_le_sum
    · intro next _
      exact hterm_nonneg next
    · exact Finset.mem_univ next0
  have hsum : ECRuntime.driftAt T V population =
      ∑ next : Finset (ECRuntime.BitString n), contribution next := by
    exact driftAt_eq_sum_weighted_decrease T
      (semoTotalTransition_stochastic lotz) V population
  have hq : q ≤ ECRuntime.driftAt T V population := by
    calc
      q ≤ contribution next0 := hchoice
      _ ≤ ∑ next : Finset (ECRuntime.BitString n), contribution next := hsingle
      _ = ECRuntime.driftAt T V population := hsum.symm
  simpa only [q, T, V] using hq

/-- The unseeded invariant is preserved by all genuine nonzero transitions. -/
theorem lotzUnseededValid_successor {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzUnseededValid next := by
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hvalid.1 hn]
      using hweight
  obtain ⟨parent, _hp, i, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  constructor
  · rw [← hnext]
    exact semoSelect_nonempty lotz population (oneBitOffspring parent i)
      hvalid.1
  · exact lotzLeadingUnique_successor_of_positive_weight
      population next hn hvalid.1 hvalid.2 hweight

/-- The real deficit is guarded to vanish outside the reachable state space. -/
noncomputable def lotzUnseededGuardedDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzUnseededValid population then
    lotzFirstCanonicalRealDeficit population else 0

/-- The guarded potential is nonnegative at every (also invalid) state. -/
theorem lotzUnseededGuardedDeficit_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzUnseededGuardedDeficit population := by
  classical
  by_cases hv : lotzUnseededValid population
  · simp only [lotzUnseededGuardedDeficit, if_pos hv]
    unfold lotzFirstCanonicalRealDeficit
    exact Nat.cast_nonneg _
  · simp [lotzUnseededGuardedDeficit, hv]

/-- The guarded potential vanishes on the auxiliary terminal states. -/
theorem lotzUnseededGuardedDeficit_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ lotzFirstCanonicalResolvedOrInvalid) :
    lotzUnseededGuardedDeficit population = 0 := by
  classical
  change ¬ lotzUnseededValid population ∨
    population ∈ lotzFirstCanonicalTarget at htarget
  rcases htarget with hbad | hdone
  · simp [lotzUnseededGuardedDeficit, hbad]
  · by_cases hv : lotzUnseededValid population
    · have heq : lotzMaxLeadingLevel population = n :=
        (lotz_maxLeadingLevel_eq_dim_iff population hv.1).mpr hdone
      simp [lotzUnseededGuardedDeficit, hv,
        lotzFirstCanonicalRealDeficit, lotzFirstCanonicalDeficit, heq]
    · simp [lotzUnseededGuardedDeficit, hv]

/-- Guarding leaves expected drift unchanged on a valid unseeded state. -/
theorem lotzUnseededGuardedDeficit_drift_eq {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzUnseededGuardedDeficit population =
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzFirstCanonicalRealDeficit population := by
  classical
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show lotzUnseededGuardedDeficit population =
      lotzFirstCanonicalRealDeficit population from
      (by simp [lotzUnseededGuardedDeficit, hvalid])]
  apply congrArg (fun z : Real => lotzFirstCanonicalRealDeficit population - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz population next = 0
  · simp [hz]
  · have hnext := lotzUnseededValid_successor
      population next hn hvalid hz
    rw [show lotzUnseededGuardedDeficit next =
      lotzFirstCanonicalRealDeficit next from
      (by simp [lotzUnseededGuardedDeficit, hnext])]

/-- The full guarded drift hypothesis for the original unseeded process. -/
theorem lotzUnseededGuardedDeficit_drift_ge {n : Nat}
    (hn : 0 < n) (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ lotzFirstCanonicalResolvedOrInvalid) :
    (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzUnseededGuardedDeficit population := by
  classical
  have hvalid : lotzUnseededValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hnotfinal : population ∉ lotzFirstCanonicalTarget := by
    intro hfinal
    exact houtside (Or.inr hfinal)
  rw [lotzUnseededGuardedDeficit_drift_eq population hn hvalid]
  exact lotz_firstCanonicalRealDeficit_drift_ge_uniform
    population hn hvalid hnotfinal

/-- Genuine LOTZ SEMO reaches its first canonical genotype from any
nonempty LeadingOnes-unique initialization in expected O(n^3) time.
This closes only the first-access phase, not the full paper theorem. -/
theorem lotzSEMO_unseeded_runtimeSup_firstCanonical_le {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : lotzUnseededValid start) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFirstCanonicalTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzFirstCanonicalRealDeficit start) := by
  classical
  have hdenom : (0 : Real) <
      (((n + 1 : Nat) : Real) * (n : Real)) := by
    have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
    positivity
  have hpositive : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) :=
    one_div_pos.mpr hdenom
  have hbound := ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition lotz) lotzFirstCanonicalResolvedOrInvalid
    lotzUnseededGuardedDeficit
    (1 / (((n + 1 : Nat) : Real) * (n : Real)))
    (semoTotalTransition_stochastic lotz)
    hpositive lotzUnseededGuardedDeficit_nonneg
    lotzUnseededGuardedDeficit_zero_on_target
    (lotzUnseededGuardedDeficit_drift_ge hn) start
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzUnseededValid q}) :
      (p ∈ lotzFirstCanonicalTarget ↔
        p ∈ lotzFirstCanonicalResolvedOrInvalid) := by
    change lotzUnseededValid p at hp
    change (p ∈ lotzFirstCanonicalTarget) ↔
      (¬ lotzUnseededValid p ∨ p ∈ lotzFirstCanonicalTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzUnseededValid q})
      (next : Finset (ECRuntime.BitString n))
      (hbad : next ∉ {q | lotzUnseededValid q}) :
      semoTotalTransition lotz p next = 0 := by
    change lotzUnseededValid p at hp
    change ¬ lotzUnseededValid next at hbad
    by_contra hnz
    exact hbad (lotzUnseededValid_successor p next hn hp hnz)
  have hsame := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzUnseededValid p}
    lotzFirstCanonicalTarget lotzFirstCanonicalResolvedOrInvalid
    hagrees hclosed start hstart
  -- Name the exact fully applied bound before transporting the target.
  -- This forces elaboration of the `ENNReal.ofReal` argument and does not
  -- rely on an unification variable created by a mixed `calc` chain.
  have hbound_at_start :
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFirstCanonicalResolvedOrInvalid start ≤
      ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        lotzFirstCanonicalRealDeficit start) := by
    simpa only [ECRuntime.additiveDriftRuntime,
      lotzUnseededGuardedDeficit, if_pos hstart] using hbound
  exact (le_of_eq hsame).trans hbound_at_start

end ECRuntimeMOCO
