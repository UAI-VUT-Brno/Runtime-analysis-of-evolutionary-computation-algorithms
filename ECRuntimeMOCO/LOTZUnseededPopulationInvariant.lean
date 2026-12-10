import ECRuntimeMOCO.LOTZSeededReachableInvariant

/-!
# M2 / Stage 652: unseeded polynomial population invariant

The seeded LOTZ runtime theorem requires one canonical genotype at the
initial time. Its *population-size* argument does not: LeadingOnes
uniqueness is already preserved by actual SEMO environmental selection,
even before the first canonical individual is discovered. This module
establishes the closed unseeded state space and its uniform cardinality
bound for every positive-probability successor of an arbitrary nonempty
LeadingOnes-unique population. First-canonical access is still open.
-/

namespace ECRuntimeMOCO

/-- Every singleton initial population satisfies the LeadingOnes
uniqueness condition, whether or not it is canonical. -/
theorem lotzLeadingUnique_singleton {n : Nat}
    (x : ECRuntime.BitString n) :
    lotzLeadingUnique ({x} : Finset (ECRuntime.BitString n)) := by
  classical
  intro a ha b hb _
  have hax : a = x := by simpa using ha
  have hbx : b = x := by simpa using hb
  exact hax.trans hbx.symm

/-- A positive-weight actual SEMO transition preserves uniqueness of the
first LOTZ objective without any canonical-seeding premise. -/
theorem lotzLeadingUnique_successor_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : lotzLeadingUnique population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzLeadingUnique next := by
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  rw [← hnext]
  exact lotzLeadingUnique_select population
    (oneBitOffspring parent index) hunique

/-- Outside the LeadingOnes-unique invariant, a valid actual SEMO state
assigns exactly zero transition mass. -/
theorem lotzLeadingUnique_bad_successor_mass_zero {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : lotzLeadingUnique population)
    (hbad : ¬ lotzLeadingUnique next) :
    semoTotalTransition lotz population next = 0 := by
  by_contra hne
  exact hbad (lotzLeadingUnique_successor_of_positive_weight
    population next hn hpop hunique hne)

/-- An arbitrary (possibly noncanonical) singleton initialization already
admits a polynomial `n+1` cardinality bound at every nonzero transition.
The remaining unseeded access phase must find its first canonical point. -/
theorem lotzLeadingUnique_successor_card_le {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : lotzLeadingUnique population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    next.card ≤ n + 1 := by
  exact lotzLeadingUnique_card_le next
    (lotzLeadingUnique_successor_of_positive_weight
      population next hn hpop hunique hweight)

end ECRuntimeMOCO
