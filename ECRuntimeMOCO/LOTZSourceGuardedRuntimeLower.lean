import ECRuntimeMOCO.LOTZSourcePotentialBoundary
import ECRuntimeMOCO.LOTZCanonicalIntervalKernelClosed
import ECRuntimeMOCO.LOTZSeededPolynomialRuntime
import ECRuntimeMOCO.OneMinMaxTrueFrontRuntime
import ECRuntime.GenericFixedTargetAdditiveDriftLower

/-!
M2-B5q: lift the ORIGINAL genotype-level SEMO row-level lower drift to
an honest finite-state runtime lower bound after the first LOTZ front point.

Pass A (source argument). The proved two-phase invariant identifies the
post-front reachable class as canonical intervals. On this class the true
SEMO transition row is supported on canonical intervals, and its expected
one-step reduction of V(n,m) is at most one. Give every other (unreachable)
archive zero potential and include it in an auxiliary target. The resulting
potential is globally nonnegative and vanishes at every auxiliary-target
state; at an invalid state the required drift hypothesis is never invoked.
Apply the existing generic fixed-target additive-drift LOWER theorem for the
original total SEMO genotype matrix. Finally use closed-invariant target
transport: after an interval start, a genuine target hit is precisely full
canonical Pareto coverage. No surrogate geometric residence times or
independence of holding times is introduced.

The first-front stopping-time transfer from arbitrary singleton init and the
source-paper tail statement remain OPEN. All results here are UNVERIFIED
until independent owner-HPC source, frozen type and transitive axiom gates.

Pass B. Reuse certified actual interval support and cardinality, Proof121
row-drift and boundary candidates, Mathlib Finset sum congruence and the
existing generic drift/runtime target-transport results.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Exactly the canonical post-first-front reachable archive shapes. -/
def lotzSourcePostFrontInterval (n : Nat)
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  ∃ lo hi : Nat, lo ≤ hi ∧ hi ≤ n ∧
    population = canonicalLOTZInterval n lo hi

/-- Nonnegative source potential guarded on the genuine post-front class. -/
noncomputable def lotzSourcePostFrontPotential (n : Nat)
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzSourcePostFrontInterval n population then
    lotzSourceLowerPotential n population.card else 0

/-- Nonreachable archives are added to the auxiliary hitting target only
for the global finite-state drift argument. -/
def lotzSourcePostFrontDoneOrInvalid (n : Nat) :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ lotzSourcePostFrontInterval n population ∨
    population ∈ lotzFullCanonicalTarget}

/-- Every actual positive-mass SEMO successor of an interval is an interval;
this is derived from the verified ORIGINAL genotype matrix. -/
theorem lotzSourcePostFrontInterval_positive_successor
    (n : Nat) (hn : 0 < n)
    (population next : Finset (ECRuntime.BitString n))
    (hvalid : lotzSourcePostFrontInterval n population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzSourcePostFrontInterval n next := by
  rcases hvalid with ⟨lo, hi, hlo, hhi, rfl⟩
  rcases canonicalLOTZInterval_actual_positive_successor_closed
      n lo hi hlo hhi hn next hweight with hsame | ⟨hleft, hnext⟩ | ⟨hright, hnext⟩
  · exact ⟨lo, hi, hlo, hhi, hsame⟩
  · exact ⟨lo - 1, hi, by omega, hhi, hnext⟩
  · exact ⟨lo, hi + 1, by omega, by omega, hnext⟩

/-- The guarded potential is nonnegative on every finite genotype archive,
including states unreachable from a genuine SEMO singleton. -/
theorem lotzSourcePostFrontPotential_nonneg (n : Nat)
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzSourcePostFrontPotential n population := by
  classical
  by_cases hv : lotzSourcePostFrontInterval n population
  · rcases hv with ⟨lo, hi, hlo, hhi, hpop⟩
    rw [lotzSourcePostFrontPotential, if_pos (show
      lotzSourcePostFrontInterval n population from
        ⟨lo, hi, hlo, hhi, hpop⟩)]
    subst population
    exact lotzSourceLowerPotential_nonneg n _
      (canonicalLOTZInterval_card_le n lo hi hhi)
  · simp [lotzSourcePostFrontPotential, hv]

/-- Every full-front canonical interval has precisely n+1 genotypes.
This is a source-target correspondence fact, not a cardinality assumption. -/
theorem lotzSourcePostFront_full_card
    (n : Nat) (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzSourcePostFrontInterval n population)
    (hfull : population ∈ lotzFullCanonicalTarget) :
    population.card = n + 1 := by
  classical
  rcases hvalid with ⟨lo, hi, hlo, hhi, hpop⟩
  have hsub : canonicalLOTZInterval n 0 n ⊆ population := by
    intro x hx
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx
    exact heq ▸ hfull j (Finset.mem_Icc.mp hj).2
  have hcount : (canonicalLOTZInterval n 0 n).card = n + 1 := by
    rw [canonicalLOTZInterval_card_eq_Icc n 0 n (le_refl n)]
    simp
  have hlower : n + 1 ≤ population.card := by
    rw [← hcount]
    exact Finset.card_le_card hsub
  have hupper : population.card ≤ n + 1 := by
    rw [hpop]
    exact canonicalLOTZInterval_card_le n lo hi hhi
  exact Nat.le_antisymm hupper hlower

/-- The guarded potential vanishes at the full front and on invalid states. -/
theorem lotzSourcePostFrontPotential_zero_target
    (n : Nat) (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ lotzSourcePostFrontDoneOrInvalid n) :
    lotzSourcePostFrontPotential n population = 0 := by
  classical
  change ¬ lotzSourcePostFrontInterval n population ∨
      population ∈ lotzFullCanonicalTarget at htarget
  rcases htarget with hbad | hfull
  · simp [lotzSourcePostFrontPotential, hbad]
  · by_cases hv : lotzSourcePostFrontInterval n population
    · rw [lotzSourcePostFrontPotential, if_pos hv]
      rw [lotzSourcePostFront_full_card n population hv hfull]
      exact lotzSourceLowerPotential_full n
    · simp [lotzSourcePostFrontPotential, hv]

/-- The original SEMO stochastic row has the same expected decrease for
our globally guarded potential and the certified interval-size potential. -/
theorem lotzSourcePostFrontPotential_row_eq
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next *
        (lotzSourcePostFrontPotential n (canonicalLOTZInterval n lo hi) -
          lotzSourcePostFrontPotential n next)) =
    (∑ next : Finset (ECRuntime.BitString n),
      (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card -
        lotzSourceLowerPotential n next.card) *
        semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next) := by
  classical
  have hvalid : lotzSourcePostFrontInterval n
      (canonicalLOTZInterval n lo hi) := ⟨lo, hi, hlo, hhi, rfl⟩
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz
      (canonicalLOTZInterval n lo hi) next = 0
  · simp [hz]
  · have hnext := lotzSourcePostFrontInterval_positive_successor n hn
      (canonicalLOTZInterval n lo hi) next hvalid hz
    rw [show lotzSourcePostFrontPotential n
        (canonicalLOTZInterval n lo hi) =
          lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card from
        (by simp only [lotzSourcePostFrontPotential, if_pos hvalid])]
    rw [show lotzSourcePostFrontPotential n next =
        lotzSourceLowerPotential n next.card from
        (by simp only [lotzSourcePostFrontPotential, if_pos hnext])]
    ring

/-- At EVERY non-target state of the actual finite SEMO matrix, the
potential's expected one-step decrease is bounded ABOVE by one. -/
theorem lotzSourcePostFrontPotential_drift_le_one
    (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hout : population ∉ lotzSourcePostFrontDoneOrInvalid n) :
    (∑ next : Finset (ECRuntime.BitString n),
      semoTotalTransition lotz population next *
        (lotzSourcePostFrontPotential n population -
          lotzSourcePostFrontPotential n next)) ≤ 1 := by
  classical
  have hvalid : lotzSourcePostFrontInterval n population := by
    by_contra hbad
    exact hout (Or.inl hbad)
  rcases hvalid with ⟨lo, hi, hlo, hhi, rfl⟩
  rw [lotzSourcePostFrontPotential_row_eq n lo hi hlo hhi hn]
  exact lotzActualInterval_expected_potential_drop_le_one n lo hi hlo hhi hn

/-- Runtime lower bound for the ORIGINAL genotype-level SEMO process
started at a genuine canonical interval, to the actual full Pareto front.
In particular, for a singleton front this bound is cubic. The first-front
arrival from a noncanonical singleton remains a distinct open obligation. -/
theorem lotzSEMO_postFront_runtimeSup_ge_sourcePotential
    (n lo hi : Nat) (hn : 0 < n) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hnotfull : (canonicalLOTZInterval n lo hi).card < n + 1) :
    ENNReal.ofReal
        (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget (canonicalLOTZInterval n lo hi) := by
  classical
  let start := canonicalLOTZInterval n lo hi
  have hstart : lotzSourcePostFrontInterval n start :=
    ⟨lo, hi, hlo, hhi, rfl⟩
  have hnotdone : start ∉ lotzSourcePostFrontDoneOrInvalid n := by
    intro hdone
    change ¬ lotzSourcePostFrontInterval n start ∨
        start ∈ lotzFullCanonicalTarget at hdone
    rcases hdone with hinvalid | hfull
    · exact hinvalid hstart
    · have hc := lotzSourcePostFront_full_card n start hstart hfull
      have hcard : (canonicalLOTZInterval n lo hi).card = n + 1 := by
        simpa only [start] using hc
      omega
  have haux := ECRuntime.proposed_genericFixedTarget_additiveDrift_runtimeLower
    (semoTotalTransition lotz) (semoTotalTransition_stochastic lotz)
    (lotzSourcePostFrontDoneOrInvalid n)
    (lotzSourcePostFrontPotential n)
    (lotzSourcePostFrontPotential_nonneg n)
    (lotzSourcePostFrontPotential_zero_target n)
    1 (by norm_num)
    (lotzSourcePostFrontPotential_drift_le_one n hn)
    start hnotdone
  have hagree (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {r | lotzSourcePostFrontInterval n r}) :
      (p ∈ lotzFullCanonicalTarget ↔
        p ∈ lotzSourcePostFrontDoneOrInvalid n) := by
    change lotzSourcePostFrontInterval n p at hp
    change (p ∈ lotzFullCanonicalTarget) ↔
      (¬ lotzSourcePostFrontInterval n p ∨
        p ∈ lotzFullCanonicalTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {r | lotzSourcePostFrontInterval n r})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | lotzSourcePostFrontInterval n r}) :
      semoTotalTransition lotz p q = 0 := by
    change lotzSourcePostFrontInterval n p at hp
    change ¬ lotzSourcePostFrontInterval n q at hq
    by_contra hweight
    exact hq (lotzSourcePostFrontInterval_positive_successor
      n hn p q hp hweight)
  have heq := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzSourcePostFrontInterval n p}
    lotzFullCanonicalTarget (lotzSourcePostFrontDoneOrInvalid n)
    hagree hclosed start hstart
  calc
    ENNReal.ofReal
        (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card) =
      ENNReal.ofReal
        (lotzSourcePostFrontPotential n start / (1 : Real)) := by
          simp only [div_one, lotzSourcePostFrontPotential, if_pos hstart]
          rfl
    _ ≤ ECRuntime.runtimeSup (semoTotalTransition lotz)
          (lotzSourcePostFrontDoneOrInvalid n) start := haux
    _ = ECRuntime.runtimeSup (semoTotalTransition lotz)
          lotzFullCanonicalTarget start := heq.symm

end ECRuntimeMOCO
