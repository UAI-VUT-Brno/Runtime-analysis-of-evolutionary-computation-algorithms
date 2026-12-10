import ECRuntimeMOCO.LOTZSourceGuardedRuntimeLower
import ECRuntimeMOCO.LOTZSourceTwoPhaseInvariant

/-!
M2-B5r: first-front-state uniformity for the genuine one-bit LOTZ SEMO.

Pass A: The actual SEMO first-front entry from any pre-front singleton is a
singleton canonical LOTZ point, at an unpredictable weight k. The verified
source genotype-kernel additive-drift lower bound was proved for ALL genuine
canonical intervals; its value for a singleton depends only on cardinality,
not on k. We certify the same cubic lower budget for EVERY possible first-front
arrival. This closes the uniform first-front-state hypothesis required by the
remaining stopping-time handoff; it is not that handoff or the complete paper.

Pass B: reuse the HPC-certified post-front true-kernel lower bound,
LOTZ cardinality identity, and source singleton potential formula. No proxy
chain, independent waiting-time assumption or new stochastic axiom.
Unverified until owner-HPC compile, type regression and transitive axiom audit.
-/
attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- Uniform cubic lower bound on source runtime from ANY one-point LOTZ
Pareto-front archive, independent of the location k of the first point. -/
theorem lotzSEMO_anyFirstFrontPoint_runtimeSup_ge_cubic
    (n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget (canonicalLOTZInterval n k k) := by
  have hcard : (canonicalLOTZInterval n k k).card = 1 := by
    rw [canonicalLOTZInterval_card_eq_Icc n k k hk]
    simp
  have hnotfull : (canonicalLOTZInterval n k k).card < n + 1 := by
    rw [hcard]
    omega
  have h := lotzSEMO_postFront_runtimeSup_ge_sourcePotential
    n k k hn (le_refl k) hk hnotfull
  simpa only [hcard, lotzSourceLowerPotential_singleton] using h

/-- The same bound applies to the literal singleton genotype first found
by SEMO, not merely an archive indexed by a chosen canonical coordinate. -/
theorem lotzSEMO_firstFrontGenotype_runtimeSup_ge_cubic
    {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hfront : (lotz parent).1 + (lotz parent).2 = n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset (ECRuntime.BitString n)) := by
  let k : Nat := (lotz parent).1
  have hk : k ≤ n := (lotz_coordinates_le parent).1
  have hcanon : parent = canonicalLOTZ n k :=
    lotz_eq_canonical_of_coordinates_sum parent hfront
  have h := lotzSEMO_anyFirstFrontPoint_runtimeSup_ge_cubic n k hn hk
  rw [hcanon]
  simpa [canonicalLOTZInterval] using h

end ECRuntimeMOCO
