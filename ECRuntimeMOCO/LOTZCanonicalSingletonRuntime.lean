import ECRuntimeMOCO.LOTZSeededPolynomialRuntime

/-!
# M2 / Stage 627: concrete canonical singleton initialization

The certified polynomial actual-SEMO runtime theorem needs a seeded,
LeadingOnes-unique initial population. A singleton containing any canonical
LOTZ genotype satisfies both assumptions outright. This is a concrete,
nonvacuous initialization class, but not a proof of canonical access for a
uniformly sampled arbitrary initial genotype.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- Every canonical singleton is a valid seeded population without an
extra environmental-selection invariant assumption. -/
theorem lotzSeededValid_canonical_singleton {n : Nat} (k : Nat)
    (hk : k ≤ n) :
    lotzSeededValid
      ({canonicalLOTZ n k} : Finset (ECRuntime.BitString n)) := by
  classical
  constructor
  · intro a ha b hb _
    have ha' : a = canonicalLOTZ n k := Finset.mem_singleton.mp ha
    have hb' : b = canonicalLOTZ n k := Finset.mem_singleton.mp hb
    exact ha'.trans hb'.symm
  · exact ⟨k, hk, Finset.mem_singleton_self _⟩

/-- An actual SEMO run initialized with one specified canonical LOTZ
individual has a certified finite polynomial expected full-canonical-front
runtime bound. No arbitrary-initialization claim is made. -/
theorem lotzSEMO_canonical_singleton_runtimeSup_le_polynomial
    {n : Nat} (hn : 0 < n) (k : Nat) (hk : k ≤ n) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget
      ({canonicalLOTZ n k} : Finset (ECRuntime.BitString n)) ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzMissingCanonicalReal
      ({canonicalLOTZ n k} : Finset (ECRuntime.BitString n))) := by
  exact lotzSEMO_seeded_runtimeSup_fullCanonical_le_polynomial
    hn _ (lotzSeededValid_canonical_singleton k hk)

end ECRuntimeMOCO
