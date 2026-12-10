import ECRuntimeMOCO.LOTZFirstCanonicalOneFlipAccess
import ECRuntimeMOCO.LOTZUnseededPopulationInvariant

/-!
# M2 / Stage 667: dimension-only access probability for first seeding

The first-canonical predecessor lemma had a state-dependent denominator.
The LeadingOnes-unique invariant (already valid before seeding) bounds
population size by n+1, producing a uniform one-generation probability
minorant whenever a fresh canonical point is one flip away. The existence
of such a predecessor from *all* initial strings is still open.
-/

namespace ECRuntimeMOCO

/-- A prescribable first-canonical mutation gives positive probability of
entering the closed seeded class, at least 1/(n(n+1)) in every valid
unseeded state. Uses the actual normalized SEMO transition matrix. -/
theorem lotzUnseeded_oneFlip_uniform_seed_access {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hunique : lotzLeadingUnique population)
    (parent : ECRuntime.BitString n) (hp : parent ∈ population)
    (index : Fin n) (k : Nat) (hk : k ≤ n)
    (hnoSeed : ∀ j : Nat, j ≤ n → canonicalLOTZ n j ∉ population)
    (hflip : oneBitOffspring parent index = canonicalLOTZ n k) :
    ∃ next : Finset (ECRuntime.BitString n),
      lotzSeededValid next ∧
      1 / ((((n + 1 : Nat) : Real) * (n : Real))) ≤
        semoTotalTransition lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  obtain ⟨next, hseed, hchoice, hdecrease⟩ :=
    lotzFirstCanonical_oneFlip_enters_seeded population parent hp index
      k hk hunique hnoSeed hflip
  have hcard : population.card ≤ n + 1 :=
    lotzLeadingUnique_card_le population hunique
  have hcardpos : (0 : Real) < (population.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨parent, hp⟩)
  have hnpos : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hnplus : (0 : Real) < ((n + 1 : Nat) : Real) := by positivity
  have hle : (population.card : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hcard
  have hfrac :
      1 / ((((n + 1 : Nat) : Real) * (n : Real))) ≤
        1 / ((population.card : Real) * (n : Real)) := by
    apply (div_le_div_iff₀ (mul_pos hnplus hnpos)
      (mul_pos hcardpos hnpos)).2
    simp only [one_mul]
    exact mul_le_mul_of_nonneg_right hle hnpos.le
  have hpop : population.Nonempty := ⟨parent, hp⟩
  refine ⟨next, hseed, ?_, hdecrease⟩
  rw [semoTotalTransition_valid_row lotz population next hpop hn]
  exact le_trans hfrac hchoice

end ECRuntimeMOCO
