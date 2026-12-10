import ECRuntimeMOCO.LOTZPolynomialSeededDrift
import ECRuntimeMOCO.LOTZGlobalParetoRetention
import ECRuntimeMOCO.SEMONonemptySupport

/-!
# M2 / Stage 617: closed seeded LOTZ state space

For actual SEMO, a canonical LOTZ genotype, once present, is never deleted.
The independently verified Pareto-retention theorem combines with Stage 612's
LeadingOnes uniqueness invariant to show that the seeded, weight-unique
population space is closed under every positive-mass transition of the
actual stochastic matrix. This prepares a guarded additive-drift argument
on the full finite population state space; initial seeding is still open.
-/

namespace ECRuntimeMOCO

/-- A LOTZ population with at least one canonical Pareto genotype and
pairwise distinct first-objective values. -/
def lotzSeededValid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  lotzLeadingUnique population ∧
    ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population

/-- Both parts of the seeded LOTZ invariant survive every environmental
selection step, including moves that propose noncanonical genotypes. -/
theorem lotzSeededValid_select {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hvalid : lotzSeededValid population) :
    lotzSeededValid (semoSelect lotz population child) := by
  obtain ⟨hunique, k, hk, hseed⟩ := hvalid
  exact ⟨lotzLeadingUnique_select population child hunique,
    ⟨k, hk, canonicalLOTZ_persistent_under_semo
      population child k hk hseed⟩⟩

/-- Every nonzero transition of the *actual* SEMO stochastic matrix
preserves seeded validity. No canonical-interval closure is assumed. -/
theorem lotzSeededValid_successor_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzSeededValid population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzSeededValid next := by
  have hpop : population.Nonempty := by
    obtain ⟨_hunique, k, _hk, hk⟩ := hvalid
    exact ⟨canonicalLOTZ n k, hk⟩
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  rw [← hnext]
  exact lotzSeededValid_select population
    (oneBitOffspring parent index) hvalid

/-- In particular, a seeded valid LOTZ state assigns zero transition
mass to any state violating either the seed or uniqueness invariant. -/
theorem lotzSeededValid_bad_successor_mass_zero {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzSeededValid population)
    (hbad : ¬ lotzSeededValid next) :
    semoTotalTransition lotz population next = 0 := by
  by_contra hpositive
  exact hbad (lotzSeededValid_successor_of_positive_weight
    population next hn hvalid hpositive)

/-- The certified polynomial drift floor applies at every incomplete
seeded-valid population, not only to a special canonical interval. -/
theorem lotzSeededValid_polynomial_drift {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hvalid : lotzSeededValid population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := by
  exact lotzMissingCanonicalReal_drift_ge_polynomial population hn
    hvalid.1 hvalid.2 hmissing

end ECRuntimeMOCO
