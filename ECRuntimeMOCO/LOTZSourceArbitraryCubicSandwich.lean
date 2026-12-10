import ECRuntimeMOCO.LOTZSourceTwoPhaseGlobalRuntimeLower
import ECRuntimeMOCO.LOTZTwoPhaseFullRuntime
import ECRuntimeMOCO.LOTZUnseededPopulationInvariant

/-!
M2-B5u: from genuine source one-bit SEMO to a TWO-SIDED cubic runtime
certificate for every arbitrary singleton genotype, with no surrogate chain.

PASS A. Proof129 owner-HPC certified the lower bound n^2(n+1)/8
from every singleton. The earlier certified genuine two-phase drift upper bound
applies to every LeadingOnes-unique nonempty population, including every
singleton, whether or not the initial string lies on the Pareto front.
Before the first all-ones string, the upper potential is (n+1) plus a
deficit at most n. Afterwards it counts missing canonical points and is at
most n+1. Hence initial potential <= 2n+1 and the drift upper certificate
is at most (n+1)n(2n+1) <= 3(n+1)^3. Combining both source-kernel
bounds proves the headline order Theta(n^3) in expected MUTATION STEPS.
This does not establish the paper's separate tail bound or its explicit
initial objective-evaluation convention.

PASS B. Reuse verified source global additive-drift LOWER theorem,
LOTZTwoPhaseFullRuntime upper theorem, and existing finite objective
invariants; no fresh stochastic hypothesis. All new results require
owner-HPC clean compilation, exact statement checks, and axiom audit.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The original-source two-phase UPPER potential has cubic-scale initial
budget at every singleton, not only at a canonical Pareto genotype. -/
theorem lotzTwoPhasePotential_singleton_le (n : Nat)
    (parent : ECRuntime.BitString n) :
    lotzTwoPhasePotential ({parent} : Finset (ECRuntime.BitString n)) ≤
      2 * (n : Real) + 1 := by
  classical
  let start : Finset (ECRuntime.BitString n) := {parent}
  by_cases hones : ECRuntime.allOnes n ∈ start
  · have h := lotz_missingCanonicalReal_le_dim_succ start
    rw [lotzTwoPhasePotential, if_pos hones]
    have hn : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg _
    push_cast at h
    linarith
  · have hdef : lotzFirstCanonicalRealDeficit start ≤ (n : Real) := by
      unfold lotzFirstCanonicalRealDeficit lotzFirstCanonicalDeficit
      exact_mod_cast Nat.sub_le n (lotzMaxLeadingLevel start)
    rw [lotzTwoPhasePotential, if_neg hones]
    push_cast
    linarith

/-- An explicit cubic UPPER bound on the original one-bit SEMO kernel,
for every initial bitstring, using the certified upper-drift theorem. -/
theorem lotzSEMO_arbitrarySingleton_runtimeSup_le_cubic
    (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget ({parent} : Finset _) ≤
        ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) := by
  classical
  let start : Finset (ECRuntime.BitString n) := {parent}
  have hvalid : lotzUnseededValid start := by
    exact ⟨by simp [start], lotzLeadingUnique_singleton parent⟩
  have hupper := lotzSEMO_unseeded_runtimeSup_fullCanonical_le_twoPhase
    hn start hvalid
  have hpot := lotzTwoPhasePotential_singleton_le n parent
  have hnR : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg _
  let x : Real := (n : Real) + 1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxy : (n : Real) ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ 2 * (n : Real) + 1 := by linarith
  have hyy : 2 * (n : Real) + 1 ≤ 3 * x := by dsimp [x]; linarith
  have hfirst : x * (n : Real) ≤ x * x :=
    mul_le_mul_of_nonneg_left hxy hx
  have hsecond : (x * (n : Real)) * (2 * (n : Real) + 1) ≤
      (x * x) * (2 * (n : Real) + 1) :=
    mul_le_mul_of_nonneg_right hfirst hy
  have hthird : (x * x) * (2 * (n : Real) + 1) ≤
      (x * x) * (3 * x) :=
    mul_le_mul_of_nonneg_left hyy (mul_nonneg hx hx)
  have hnumeric : (x * (n : Real)) *
      lotzTwoPhasePotential start ≤ 3 * x ^ 3 := by
    have ha : 0 ≤ x * (n : Real) := mul_nonneg hx hnR
    have hb : (x * (n : Real)) * lotzTwoPhasePotential start ≤
      (x * (n : Real)) * (2 * (n : Real) + 1) :=
      mul_le_mul_of_nonneg_left hpot ha
    calc
      _ ≤ (x * (n : Real)) * (2 * (n : Real) + 1) := hb
      _ ≤ (x * x) * (2 * (n : Real) + 1) := hsecond
      _ ≤ (x * x) * (3 * x) := hthird
      _ = 3 * x ^ 3 := by ring
  have hbudget : ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzTwoPhasePotential start ≤ 3 * ((n : Real) + 1) ^ 3 := by
    unfold ECRuntime.additiveDriftRuntime
    rw [one_div, inv_inv]
    -- The drift budget casts the natural index `(n + 1)` to reals,
    -- while `hnumeric` uses the real abbreviation `x`.  The expressions
    -- agree after explicit cast normalization, not by definitional equality.
    simpa only [x, Nat.cast_add, Nat.cast_one] using hnumeric
  exact hupper.trans (ENNReal.ofReal_le_ofReal hbudget)

/-- The two certified actual-kernel drift directions give an explicit
Theta(n^3) expected mutation-step sandwich from EVERY singleton genotype.
No assumption of independent waiting times is used. -/
theorem lotzSEMO_arbitrarySingleton_runtimeSup_cubic_sandwich
    (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) ∧
    ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset _) ≤
      ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) := by
  exact ⟨lotzSEMO_arbitrarySingleton_runtimeSup_ge_cubic n parent hn,
    lotzSEMO_arbitrarySingleton_runtimeSup_le_cubic n parent hn⟩

end ECRuntimeMOCO
