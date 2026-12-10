import ECRuntimeMOCO.LOTZObjectiveFrontRuntime
import ECRuntimeMOCO.LOTZCanonicalSingletonRuntime

/-!
# M2 / Stage 637: actual objective-front runtime from a canonical singleton

The source-facing target is representation of every Pareto objective vector,
not merely possession of a named list of canonical genotypes.  This module
combines the verified objective-target transport with a concrete initial
state that provably satisfies the seeded population invariant.  It makes no
claim about the source paper's first-canonical-point phase from arbitrary
initialization; that is the remaining central M2 proof obligation.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- For any canonical LOTZ initial individual, actual SEMO reaches the
full Pareto front in objective space within the seeded polynomial
expected-runtime certificate.  No abstract seededness assumption occurs
in the statement: it is discharged by the concrete singleton witness. -/
theorem lotzSEMO_canonical_singleton_fullObjective_runtime_le
    {n : Nat} (hn : 0 < n) (k : Nat) (hk : k ≤ n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullObjectiveTarget
      ({canonicalLOTZ n k} : Finset (ECRuntime.BitString n)) ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzMissingCanonicalReal
      ({canonicalLOTZ n k} : Finset (ECRuntime.BitString n))) := by
  classical
  exact lotzSEMO_seeded_runtimeSup_fullObjective_le_polynomial
    hn _ (lotzSeededValid_canonical_singleton k hk)

end ECRuntimeMOCO
