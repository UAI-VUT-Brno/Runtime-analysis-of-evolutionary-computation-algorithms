import ECRuntimeMOCO.OneMinMaxPopulationSize

-- The source weak-dominance filter occurs in a theorem *statement*.
-- Decidability must therefore be available during elaboration of its type,
-- not only inside the tactic proof that follows.
attribute [local instance] Classical.propDecidable

/-!
# M3-B6p — actual Algorithm 1 ties: source/Lean one-step observation bridge

Pass A. Algorithm 1 of Covantes Osuna et al. (2020) accepts a child if no
*strictly* dominating parent exists and removes incumbents *weakly*
dominated by the accepted child. For OneMinMax, no attainable genotype
strictly dominates any other; consequently an equal-objective child
replaces its representative in the source, whereas the existing certified
`semoSelect` rejects it. This is a real difference between genotype-level
transition kernels, and an exact genotype equality claim would be false.

Nevertheless the represented Hamming-weight set has precisely the same
one-step update: insertion of the child's Hamming weight.  The proof is
for the literal strict-rejection/weak-removal selection convention and
works for arbitrary finite source archives, not just a canonical proxy.
This removes the deterministic observable tie discrepancy; a separate
stochastic source transition-row and whole-path coupling is STILL OPEN.

Pass B. Reuse certified `oneMinMax_no_strictDominance`,
`oneMinMax_weakDominates_iff`, and `oneMinMaxPopulation_weights_step`,
plus `Finset` set/image membership facts. No change to certified `semoSelect`.
-/

namespace ECRuntimeMOCO

/-- Original source SEMO selection semantics: a mutation is rejected only
when *strictly* dominated; every weakly dominated archive member, including
an equal-objective representative, is removed on acceptance. -/
noncomputable def oneMinMaxSourceStrictSelect {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    Finset (ECRuntime.BitString n) := by
  classical
  exact if ∃ parent ∈ population,
      strictDominates (oneMinMax parent) (oneMinMax child) then population
    else insert child (population.filter (fun parent =>
      ¬ weakDominates (oneMinMax child) (oneMinMax parent)))

/-- Under OneMinMax, strict source rejection can never occur, even if the
archived genotypes are not canonical representatives. -/
theorem oneMinMaxSourceStrictSelect_eq_filter_insert {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    oneMinMaxSourceStrictSelect population child =
      insert child (population.filter (fun parent =>
        ¬ weakDominates (oneMinMax child) (oneMinMax parent))) := by
  classical
  have hnot : ¬ ∃ parent ∈ population,
      strictDominates (oneMinMax parent) (oneMinMax child) := by
    rintro ⟨parent, _, hstrict⟩
    exact oneMinMax_no_strictDominance parent child hstrict
  simp [oneMinMaxSourceStrictSelect, hnot]

/-- Source SEMO's objective-equal replacement and the repository SEMO's
objective-equal rejection produce IDENTICAL represented-weight updates. -/
theorem oneMinMaxSourceStrictSelect_weights_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights (oneMinMaxSourceStrictSelect population child) =
      insert (ECRuntime.oneCount child) (representedWeights population) := by
  classical
  rw [oneMinMaxSourceStrictSelect_eq_filter_insert]
  ext k
  simp only [representedWeights, Finset.image_insert, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · rintro (hweight | ⟨p, hpfilter, hcount⟩)
    · exact Or.inl hweight
    · exact Or.inr ⟨p, (Finset.mem_filter.mp hpfilter).1, hcount⟩
  · rintro (hweight | ⟨p, hp, hcount⟩)
    · exact Or.inl hweight
    · by_cases hmatch : ECRuntime.oneCount p = ECRuntime.oneCount child
      · exact Or.inl (by
          calc
            k = ECRuntime.oneCount p := hcount.symm
            _ = ECRuntime.oneCount child := hmatch)
      · have hnot :
            ¬ weakDominates (oneMinMax child) (oneMinMax p) := by
          intro hdom
          exact hmatch ((oneMinMax_weakDominates_iff child p).mp hdom).symm
        exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hp, hnot⟩, hcount⟩

/-- The precisely stated *observable* selection correspondence; no claim
that genotype populations or their unprojected transition kernels agree. -/
theorem oneMinMax_sourceStrictSelect_observationally_eq_semoSelect {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights (oneMinMaxSourceStrictSelect population child) =
      representedWeights (semoSelect oneMinMax population child) := by
  rw [oneMinMaxSourceStrictSelect_weights_step,
    oneMinMaxPopulation_weights_step]

end ECRuntimeMOCO
