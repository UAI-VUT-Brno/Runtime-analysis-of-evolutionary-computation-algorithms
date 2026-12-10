import ECRuntimeMOCO.LOTZCanonicalUniqueness
import ECRuntimeMOCO.LOTZSeededReachableInvariant

/-!
# M2 / Stage 657: first canonical LOTZ access from a one-bit neighbor

An arbitrary actual SEMO population may contain no canonical LOTZ genotype.
If a member is one bit away from a fresh canonical point, the prescribed
mutation has positive transition weight, is always accepted, and strictly
reduces the canonical deficit. If the source is LeadingOnes-unique, the
successor is already in the closed seeded runtime invariant.
This is a local unseeded-access result; proving reachability of such a
neighbor from *every* initialization remains open.
-/

namespace ECRuntimeMOCO

/-- A one-bit mutation from any population member to an unseen canonical
point yields an actual SEMO transition with the prescribed choice mass. -/
theorem lotzFirstCanonical_oneFlip_progress {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) (hp : parent ∈ population)
    (index : Fin n) (k : Nat) (hk : k ≤ n)
    (hfresh : canonicalLOTZ n k ∉ population)
    (hflip : oneBitOffspring parent index = canonicalLOTZ n k) :
    ∃ next : Finset (ECRuntime.BitString n),
      canonicalLOTZ n k ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  let choice : SEMOChoice population := ⟨parent, hp, index⟩
  refine ⟨semoSelect lotz population (canonicalLOTZ n k), ?_, ?_, ?_⟩
  · exact canonicalLOTZ_fresh_accepted_any_population population k hk hfresh
  · have hchoice : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n k := by
      simpa [choice] using hflip
    rw [← hchoice]
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice
  · exact lotzMissingCanonicalCount_strict_of_fresh
      population k hk hfresh

/-- If a population is LeadingOnes-unique but has no canonical resident,
a one-bit canonical mutation enters the preserved seeded-valid class with
positive genuine transition weight. -/
theorem lotzFirstCanonical_oneFlip_enters_seeded {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) (hp : parent ∈ population)
    (index : Fin n) (k : Nat) (hk : k ≤ n)
    (hunique : lotzLeadingUnique population)
    (hnoSeed : ∀ j : Nat, j ≤ n → canonicalLOTZ n j ∉ population)
    (hflip : oneBitOffspring parent index = canonicalLOTZ n k) :
    ∃ next : Finset (ECRuntime.BitString n),
      lotzSeededValid next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  let next := semoSelect lotz population (canonicalLOTZ n k)
  let choice : SEMOChoice population := ⟨parent, hp, index⟩
  refine ⟨next, ?_, ?_, ?_⟩
  · refine ⟨lotzLeadingUnique_select population (canonicalLOTZ n k) hunique,
        ⟨k, hk, ?_⟩⟩
    exact canonicalLOTZ_fresh_accepted_any_population
      population k hk (hnoSeed k hk)
  · have hchoice : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n k := by
      simpa [choice] using hflip
    dsimp [next]
    rw [← hchoice]
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice
  · exact lotzMissingCanonicalCount_strict_of_fresh
      population k hk (hnoSeed k hk)

end ECRuntimeMOCO
