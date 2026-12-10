import ECRuntimeMOCO.LOTZSeededReachableInvariant
import ECRuntimeMOCO.LOTZEndpointPopulation

/-!
# M2 — the exact stochastic-phase handoff at first canonical access

Pass A: If a population is LeadingOnes-unique and contains `allOnes n`,
then it has a canonical LOTZ genotype (`canonicalLOTZ n n = allOnes n`)
and thus satisfies the existing seeded-valid invariant. This is a necessary
interface for a future strong-Markov decomposition: the first-stage hitting
time ends in a *random* seeded-valid population, not in a fixed singleton.
No independence of phases or unconditional seeded runtime is assumed.

Pass B: Reuse the existing verified `canonicalLOTZ_full` and
`lotzSeededValid` declarations. The more substantial two-phase hitting-time
bound remains a separate critical obligation; this is a compiler-pending
handoff candidate and must not be promoted without all three checks.
-/

namespace ECRuntimeMOCO

/-- At the first all-ones canonical endpoint, the existing unseeded
LeadingOnes-unique invariant supplies the exact seeded phase invariant. -/
theorem lotz_seededValid_of_allOnes {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : lotzLeadingUnique population)
    (hones : ECRuntime.allOnes n ∈ population) :
    lotzSeededValid population := by
  refine ⟨hunique, n, le_refl n, ?_⟩
  simpa only [canonicalLOTZ_full] using hones

end ECRuntimeMOCO
