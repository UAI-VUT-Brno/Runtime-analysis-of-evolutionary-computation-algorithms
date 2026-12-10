import ECRuntimeMOCO.LOTZSourceArbitraryCubicSandwich
import ECRuntimeMOCO.LOTZTwoPhaseFullRuntime

/-!
M2-B5w, Pass A. The source tail bound needs a conditional, uniform bound on
remaining completion time after ANY reachable, nonempty LeadingOnes-unique
population. The previously certified arbitrary-singleton upper bound is
INSUFFICIENT for that purpose: a strong-Markov restart can begin at a
multi-individual archive. The certified two-phase upper-drift theorem already
applies to all such actual source states. Bound its potential uniformly by
2*n+1 (not only at singleton starts) and discharge the numerical cubic bound.

The uniform residual expectation is a legitimate input for a subsequent
strong-Markov/Markov-inequality block-tail argument, which is NOT claimed
by this module. No fictitious independent holding times are introduced.

Pass B: reuse the owner-certified LOTZTwoPhaseFullRuntime, existing source
potential, and the arithmetic proof from LOTZSourceArbitraryCubicSandwich.
New candidate; HPC build, frozen type regression and axiom audit required.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The real two-phase source potential is bounded uniformly on ALL
populations, including multi-individual archives visited after the first
canonical point. No singleton hypothesis is used. -/
theorem lotzTwoPhasePotential_uniform_le (n : Nat)
    (population : Finset (ECRuntime.BitString n)) :
    lotzTwoPhasePotential population ≤ 2 * (n : Real) + 1 := by
  classical
  by_cases hones : ECRuntime.allOnes n ∈ population
  · have h := lotz_missingCanonicalReal_le_dim_succ population
    rw [lotzTwoPhasePotential, if_pos hones]
    push_cast at h
    linarith
  · have hdef : lotzFirstCanonicalRealDeficit population ≤ (n : Real) := by
      unfold lotzFirstCanonicalRealDeficit lotzFirstCanonicalDeficit
      exact_mod_cast Nat.sub_le n (lotzMaxLeadingLevel population)
    rw [lotzTwoPhasePotential, if_neg hones]
    push_cast
    linarith

/-- Uniform cubic expected REMAINING mutation-step bound for the actual
source SEMO transition from every source-valid archive. This is stronger
than the certified singleton upper result and is the missing quantitative
premise for a stopped-chain tail argument. -/
theorem lotzSEMO_valid_runtimeSup_le_uniform_cubic
    (n : Nat) (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (hvalid : lotzUnseededValid population) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget population ≤
    ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) := by
  classical
  have hupper := lotzSEMO_unseeded_runtimeSup_fullCanonical_le_twoPhase
    hn population hvalid
  have hpot := lotzTwoPhasePotential_uniform_le n population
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
      lotzTwoPhasePotential population ≤ 3 * x ^ 3 := by
    have ha : 0 ≤ x * (n : Real) := mul_nonneg hx hnR
    have hb : (x * (n : Real)) * lotzTwoPhasePotential population ≤
      (x * (n : Real)) * (2 * (n : Real) + 1) :=
      mul_le_mul_of_nonneg_left hpot ha
    calc
      _ ≤ (x * (n : Real)) * (2 * (n : Real) + 1) := hb
      _ ≤ (x * x) * (2 * (n : Real) + 1) := hsecond
      _ ≤ (x * x) * (3 * x) := hthird
      _ = 3 * x ^ 3 := by ring
  have hbudget : ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzTwoPhasePotential population ≤ 3 * ((n : Real) + 1) ^ 3 := by
    unfold ECRuntime.additiveDriftRuntime
    rw [one_div, inv_inv]
    simpa only [x, Nat.cast_add, Nat.cast_one] using hnumeric
  exact hupper.trans (ENNReal.ofReal_le_ofReal hbudget)

end ECRuntimeMOCO
