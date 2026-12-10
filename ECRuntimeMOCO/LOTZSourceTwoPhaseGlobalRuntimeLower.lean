import ECRuntimeMOCO.LOTZSourceTwoPhasePreFrontDrift
import ECRuntimeMOCO.LOTZSourceGuardedRuntimeLower
import ECRuntime.GenericFixedTargetAdditiveDriftLower

/-!
M2-B5t. PASS A (source mathematics): the true one-bit SEMO Markov matrix
preserves the pre-first-Pareto singleton / post-first-Pareto canonical interval
class. The fixed cardinality budget has *zero* expected decrease in the first
phase (certified Proof126), and expected decrease at most 1 in the second
phase (certified Proof122). Use ONE guarded potential and the original finite
stochastic matrix; no independent geometric residence times or invented
strong-Markov assumption. The target comprises the genuine full LOTZ front
plus genuinely unreachable invalid populations. Target transport uses the
verified closed-invariant runtime equality. Expected lower budget at EVERY
single-genotype initialization is n^2(n+1)/8 for n>0.

PASS B: the two-phase global additive-drift transfer below is UNVERIFIED.
Do not claim the source theorem until exact-type, compilation, and transitive
axiom checks pass on the owner's HPC. The source's separate tail estimate and
initial-evaluation accounting remain additional open correspondence items.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Auxiliary target adds only archives outside the closed original-source
singleton/interval reachable class. -/
def lotzSourceTwoPhaseDoneOrInvalid (n : Nat) :
    Set (Finset (ECRuntime.BitString n)) :=
  {p | ¬ lotzSourceTwoPhaseState n p ∨ p ∈ lotzFullCanonicalTarget}

/-- A real full-front target cannot lie in the pre-Pareto singleton phase. -/
theorem lotzSourceTwoPhase_full_not_preFront (n : Nat)
    (parent : ECRuntime.BitString n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hfull : ({parent} : Finset (ECRuntime.BitString n)) ∈
      lotzFullCanonicalTarget) : False := by
  classical
  have hz : canonicalLOTZ n 0 = parent := by
    exact Finset.mem_singleton.mp (hfull 0 (Nat.zero_le n))
  have hfront : (lotz parent).1 + (lotz parent).2 = n := by
    rw [← hz, lotz_canonicalLOTZ n 0 (Nat.zero_le n)]
    simp
  omega

/-- The genuine two-phase source budget vanishes at every auxiliary target. -/
theorem lotzSourceTwoPhasePotential_zero_target (n : Nat)
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ lotzSourceTwoPhaseDoneOrInvalid n) :
    lotzSourceTwoPhasePotential n population = 0 := by
  classical
  change ¬ lotzSourceTwoPhaseState n population ∨
    population ∈ lotzFullCanonicalTarget at htarget
  rcases htarget with hbad | hfull
  · simp [lotzSourceTwoPhasePotential, hbad]
  · by_cases hv : lotzSourceTwoPhaseState n population
    · rcases hv with ⟨parent, hp, hpre⟩ | ⟨lo, hi, hlo, hhi, hp⟩
      · have hsingle : ({parent} : Finset (ECRuntime.BitString n)) ∈
            lotzFullCanonicalTarget := by
          simpa only [hp] using hfull
        exact (lotzSourceTwoPhase_full_not_preFront n parent hpre hsingle).elim
      · have hvalid : lotzSourceTwoPhaseState n population :=
          Or.inr ⟨lo, hi, hlo, hhi, hp⟩
        have hpost : lotzSourcePostFrontInterval n population :=
          ⟨lo, hi, hlo, hhi, hp⟩
        rw [lotzSourceTwoPhasePotential, if_pos hvalid]
        rw [lotzSourcePostFront_full_card n population hpost hfull]
        exact lotzSourceLowerPotential_full n
    · simp [lotzSourceTwoPhasePotential, hv]

/-- On an actual canonical interval, the original source two-phase budget
has exactly the certified source interval-budget expected row decrease. -/
theorem lotzSourceTwoPhasePotential_postFront_row_eq
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next *
        (lotzSourceTwoPhasePotential n (canonicalLOTZInterval n lo hi) -
          lotzSourceTwoPhasePotential n next)) =
    (∑ next : Finset (ECRuntime.BitString n),
      (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card -
        lotzSourceLowerPotential n next.card) *
        semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next) := by
  classical
  have hvalid : lotzSourceTwoPhaseState n
      (canonicalLOTZInterval n lo hi) :=
    Or.inr ⟨lo, hi, hlo, hhi, rfl⟩
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz
      (canonicalLOTZInterval n lo hi) next = 0
  · simp [hz]
  · have hnext := lotzSourceTwoPhaseState_positive_successor
      n hn (canonicalLOTZInterval n lo hi) next hvalid hz
    rw [show lotzSourceTwoPhasePotential n
        (canonicalLOTZInterval n lo hi) =
        lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card from
      (by simp only [lotzSourceTwoPhasePotential, if_pos hvalid])]
    rw [show lotzSourceTwoPhasePotential n next =
        lotzSourceLowerPotential n next.card from
      (by simp only [lotzSourceTwoPhasePotential, if_pos hnext])]
    ring

/-- The GLOBAL source-matrix one-step drift budget is <=1 at every
reachable state, INCLUDING arbitrary prefront initial genotypes. -/
theorem lotzSourceTwoPhasePotential_drift_le_one (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzSourceTwoPhaseState n population) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz population next *
        (lotzSourceTwoPhasePotential n population -
          lotzSourceTwoPhasePotential n next)) ≤ 1 := by
  classical
  rcases hvalid with ⟨parent, rfl, hpre⟩ |
    ⟨lo, hi, hlo, hhi, rfl⟩
  · rw [lotzSourceTwoPhasePotential_preFront_drift_zero parent hn hpre]
    norm_num
  · rw [lotzSourceTwoPhasePotential_postFront_row_eq n lo hi hlo hhi hn]
    exact lotzActualInterval_expected_potential_drop_le_one n lo hi hlo hhi hn

/-- Drift at all nonterminal states for the actual globally guarded source
matrix: invalid/unreachable states were added to the target, not the chain. -/
theorem lotzSourceTwoPhasePotential_global_drift (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hout : population ∉ lotzSourceTwoPhaseDoneOrInvalid n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz population next *
        (lotzSourceTwoPhasePotential n population -
          lotzSourceTwoPhasePotential n next)) ≤ 1 := by
  apply lotzSourceTwoPhasePotential_drift_le_one n hn population
  by_contra hbad
  exact hout (Or.inl hbad)

/-- The uniform genuine source lower bound from any single starting
bitstring, not only a seeded canonical Pareto point. -/
theorem lotzSEMO_arbitrarySingleton_runtimeSup_ge_cubic
    (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) := by
  classical
  let start : Finset (ECRuntime.BitString n) := {parent}
  have hstart : lotzSourceTwoPhaseState n start :=
    lotzSourceTwoPhaseState_initial n parent
  have hnotfull : start ∉ lotzFullCanonicalTarget := by
    intro hfull
    rcases hstart with ⟨p, hp, hpre⟩ | ⟨lo, hi, hlo, hhi, hp⟩
    · have hsingle : ({p} : Finset (ECRuntime.BitString n)) ∈
          lotzFullCanonicalTarget := by
        simpa only [hp] using hfull
      exact lotzSourceTwoPhase_full_not_preFront n p hpre hsingle
    · have hpost : lotzSourcePostFrontInterval n start :=
        ⟨lo, hi, hlo, hhi, hp⟩
      have hcount := lotzSourcePostFront_full_card n start hpost hfull
      have hsingle : start.card = 1 := by simp [start]
      omega
  have hnotdone : start ∉ lotzSourceTwoPhaseDoneOrInvalid n := by
    intro hdone
    change ¬ lotzSourceTwoPhaseState n start ∨
      start ∈ lotzFullCanonicalTarget at hdone
    exact hdone.elim (fun bad => bad hstart) (fun hf => hnotfull hf)
  have haux := ECRuntime.proposed_genericFixedTarget_additiveDrift_runtimeLower
    (semoTotalTransition lotz) (semoTotalTransition_stochastic lotz)
    (lotzSourceTwoPhaseDoneOrInvalid n)
    (lotzSourceTwoPhasePotential n)
    (lotzSourceTwoPhasePotential_nonneg n)
    (lotzSourceTwoPhasePotential_zero_target n)
    1 (by norm_num)
    (lotzSourceTwoPhasePotential_global_drift n hn)
    start hnotdone
  have hagree (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {r | lotzSourceTwoPhaseState n r}) :
      (p ∈ lotzFullCanonicalTarget ↔
        p ∈ lotzSourceTwoPhaseDoneOrInvalid n) := by
    change lotzSourceTwoPhaseState n p at hp
    change (p ∈ lotzFullCanonicalTarget) ↔
      (¬ lotzSourceTwoPhaseState n p ∨ p ∈ lotzFullCanonicalTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {r | lotzSourceTwoPhaseState n r})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | lotzSourceTwoPhaseState n r}) :
      semoTotalTransition lotz p q = 0 := by
    change lotzSourceTwoPhaseState n p at hp
    change ¬ lotzSourceTwoPhaseState n q at hq
    by_contra hweight
    exact hq (lotzSourceTwoPhaseState_positive_successor
      n hn p q hp hweight)
  have heq := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzSourceTwoPhaseState n p}
    lotzFullCanonicalTarget (lotzSourceTwoPhaseDoneOrInvalid n)
    hagree hclosed start hstart
  have hcard : start.card = 1 := by simp [start]
  have hbudget : lotzSourceTwoPhasePotential n start =
      (n : Real) ^ 2 * ((n : Real) + 1) / 8 := by
    rw [lotzSourceTwoPhasePotential, if_pos hstart, hcard]
    exact lotzSourceLowerPotential_singleton n
  calc
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) =
        ENNReal.ofReal (lotzSourceTwoPhasePotential n start / (1 : Real)) := by
          rw [div_one, hbudget]
    _ ≤ ECRuntime.runtimeSup (semoTotalTransition lotz)
          (lotzSourceTwoPhaseDoneOrInvalid n) start := haux
    _ = ECRuntime.runtimeSup (semoTotalTransition lotz)
          lotzFullCanonicalTarget start := heq.symm

end ECRuntimeMOCO
