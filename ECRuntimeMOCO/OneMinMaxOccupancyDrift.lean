import ECRuntimeMOCO.OneMinMaxBoundaryOccupancyFormula
import ECRuntimeMOCO.OneMinMaxConcreteDrift

/-!
# M3 / Proof 56: state-dependent drift from the genuine SEMO occupancy hazard

Pass A. At every valid OneMinMax population, each parent and bit is sampled
with actual weight 1/(|P| n). For each parent of Hamming weight k, a
successful boundary mutation contributes (n-k) choices if k+1 is absent,
and k choices if k-1 is absent. These alternatives are disjoint. The
already verified occupancy identity sums *all* such legal choices.
Their mass is at most the actual archive-expansion probability, which is
at most the expected decrease of the missing-objective-level potential.
Hence the complete occupancy sum is a genuine state-dependent lower bound
for the stochastic drift (not only a uniform coarse 1/n^2 bound).

This candidate establishes the exact hazard-to-drift interface needed by
M3-B4, but NOT the missing geometry inequality (hazard >= m/[n(n+1)])
or the harmonic variable-drift runtime. Its only algorithmic assumptions
are nonempty population and n>0, already required by the actual SEMO row.

Pass B. Compose the certified all-boundary aggregation, exact occupancy
formula and true-kernel drift bound, preserving their theorem types.
Source is unverified until independent build, pin and axiom checks pass.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The exact missing-neighbor occupancy expression lower-bounds the
expected one-step decrease in missing OneMinMax Pareto objective levels
under the actual uniform SEMO population kernel. -/
theorem oneMinMaxMissingReal_drift_ge_boundary_occupancy {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hnonempty : population.Nonempty) (hn : 0 < n) :
    (∑ parent ∈ population,
        ((if ECRuntime.oneCount parent + 1 ∉ representedWeights population
          then ((n - ECRuntime.oneCount parent : Nat) : Real) /
            ((population.card : Real) * (n : Real)) else 0) +
         (if ECRuntime.oneCount parent - 1 ∉ representedWeights population
          then (ECRuntime.oneCount parent : Real) /
            ((population.card : Real) * (n : Real)) else 0))) ≤
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population := by
  classical
  calc
    (∑ parent ∈ population,
        ((if ECRuntime.oneCount parent + 1 ∉ representedWeights population
          then ((n - ECRuntime.oneCount parent : Nat) : Real) /
            ((population.card : Real) * (n : Real)) else 0) +
         (if ECRuntime.oneCount parent - 1 ∉ representedWeights population
          then (ECRuntime.oneCount parent : Real) /
            ((population.card : Real) * (n : Real)) else 0))) =
        oneMinMaxAllBoundaryChoiceMass population :=
          (oneMinMax_allBoundaryChoiceMass_eq_occupancy population).symm
    _ ≤ oneMinMaxExpansionMass population :=
      oneMinMaxExpansionMass_ge_all_boundary_choices population
    _ ≤ ECRuntime.driftAt (semoTotalTransition oneMinMax)
          oneMinMaxMissingReal population :=
      oneMinMaxMissingReal_drift_ge_expansion population hnonempty hn

end ECRuntimeMOCO
