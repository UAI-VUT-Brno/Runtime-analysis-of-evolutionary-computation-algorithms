import ECRuntimeMOCO.LOTZFirstCanonicalOneFlipAccess
import ECRuntimeMOCO.LOTZUnseededPopulationInvariant

/-!
# M2 / Stage 662: first canonical hit from a noncanonical singleton

The actual SEMO initialization is often a single, arbitrary bitstring.
A noncanonical singleton satisfies LeadingOnes uniqueness automatically.
If one prescribed bit flip creates a canonical LOTZ point, its genuine
transition already enters the seeded invariant and decreases the deficit.
Proving access to such a predecessor from every initial string is open.
-/

namespace ECRuntimeMOCO

/-- A one-bit canonical successor from a singleton with no canonical
resident gives a genuine SEMO positive-weight transition into the
seeded-valid state class and strictly advances canonical coverage. -/
theorem lotzSingleton_oneFlip_enters_seeded {n : Nat}
    (parent : ECRuntime.BitString n) (index : Fin n)
    (k : Nat) (hk : k ≤ n)
    (hnoncanonical : forall j : Nat, j ≤ n ->
      parent ≠ canonicalLOTZ n j)
    (hflip : oneBitOffspring parent index = canonicalLOTZ n k) :
    exists next : Finset (ECRuntime.BitString n),
      lotzSeededValid next ∧
      1 / ((({parent} : Finset (ECRuntime.BitString n)).card : Real) *
        (n : Real)) ≤
        semoTransitionWeight lotz {parent} next ∧
      lotzMissingCanonicalCount next <
        lotzMissingCanonicalCount ({parent} : Finset (ECRuntime.BitString n)) := by
  classical
  have hmem : parent ∈ ({parent} : Finset (ECRuntime.BitString n)) := by simp
  have hnone : forall j : Nat, j ≤ n ->
      canonicalLOTZ n j ∉ ({parent} : Finset (ECRuntime.BitString n)) := by
    intro j hj
    simpa only [Finset.mem_singleton] using (hnoncanonical j hj).symm
  exact lotzFirstCanonical_oneFlip_enters_seeded
    ({parent} : Finset (ECRuntime.BitString n)) parent hmem index
      k hk (lotzLeadingUnique_singleton parent) hnone hflip

end ECRuntimeMOCO
