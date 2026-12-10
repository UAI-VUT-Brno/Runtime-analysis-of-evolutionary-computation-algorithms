import ECRuntimeMOCO.LOTZTwoPhaseUnseededDrift

/-!
# M2 / Proof 55: seeded-phase drift of the genuine two-phase potential

Pass A (mathematics). Once the all-ones canonical LOTZ genotype appears,
it persists under every positive-probability actual SEMO transition.
Consequently the two-phase potential agrees with the missing-canonical
potential both at the current state and at all positive-mass successors.
Zero-mass successors contribute nothing. Thus their expected drifts agree.
The certified seeded, LeadingOnes-unique drift floor applies whenever the
canonical front is incomplete, without assuming a canonical interval.

Pass B (Lean). Use the exact certified Pareto-genotype retention theorem,
the actual SEMO transition-choice support lemma, and the seeded polynomial
drift theorem. Expand drift and equate each finite-sum term. All source
statements are new candidates, never imported into the promoted facade
until the user's independent three-gate verification succeeds.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The all-ones Pareto genotype cannot disappear along a genuine
nonzero-probability LOTZ SEMO transition. -/
theorem lotz_allOnes_persistent_of_positive_transition {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hones : ECRuntime.allOnes n ∈ population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    ECRuntime.allOnes n ∈ next := by
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hvalid.1 hn]
      using hweight
  obtain ⟨parent, _hp, i, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  have hcanonical : canonicalLOTZ n n ∈ population := by
    simpa only [canonicalLOTZ_full] using hones
  have hstay := canonicalLOTZ_persistent_under_semo
    population (oneBitOffspring parent i) n (le_refl n) hcanonical
  rw [← hnext]
  simpa only [canonicalLOTZ_full] using hstay

/-- At a seeded valid population, the two-phase potential has exactly
the same expected drift as the certified missing-canonical potential. -/
theorem lotz_twoPhasePotential_seeded_drift_eq_missing {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hones : ECRuntime.allOnes n ∈ population) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhasePotential population =
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzMissingCanonicalReal population := by
  classical
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show lotzTwoPhasePotential population =
      lotzMissingCanonicalReal population from
    (by simp only [lotzTwoPhasePotential, if_pos hones])]
  apply congrArg (fun z : Real => lotzMissingCanonicalReal population - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz population next = 0
  · simp [hz]
  · have hnext := lotz_allOnes_persistent_of_positive_transition
      population next hn hvalid hones hz
    rw [show lotzTwoPhasePotential next =
      lotzMissingCanonicalReal next from
      (by simp only [lotzTwoPhasePotential, if_pos hnext])]

/-- The actual complete-front drift floor during the seeded phase.
No assumption that all surviving genotypes are canonical is used. -/
theorem lotz_twoPhasePotential_seeded_drift_ge_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzUnseededValid population)
    (hones : ECRuntime.allOnes n ∈ population)
    (hnotfull : population ∉ lotzFullCanonicalTarget) :
    (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzTwoPhasePotential population := by
  have hseed : lotzSeededValid population :=
    lotz_seededValid_of_allOnes population hvalid.2 hones
  have hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population := by
    by_contra hnone
    have hfull : population ∈ lotzFullCanonicalTarget := by
      intro j hj
      by_contra hjnot
      exact hnone ⟨j, hj, hjnot⟩
    exact hnotfull hfull
  rw [lotz_twoPhasePotential_seeded_drift_eq_missing population hn hvalid hones]
  exact lotzSeededValid_polynomial_drift population hn hseed hmissing

end ECRuntimeMOCO
