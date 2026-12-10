import ECRuntimeMOCO.LOTZUnseededFirstCanonicalRuntime
import ECRuntimeMOCO.LOTZFirstCanonicalSeededEntry
import ECRuntimeMOCO.LOTZSeededPolynomialRuntime

/-!
# M2 / Proof 52: one-potential route to complete-front runtime

Pass A (mathematics): The usual two-phase stopping-time argument can be
replaced by a *single* potential for the actual population Markov chain.
Before the first all-ones genotype, use (n+1) + (n - max LeadingOnes).
Once all-ones is present, use the number of missing canonical genotypes.
The latter is always <= n+1. Thus a transition across the boundary
cannot increase the potential, and its decrease is at least the decrease
of the unseeded deficit (the new deficit is zero). Transitions that stay
in the first phase have exactly the same potential decrease as the first
phase deficit. In the seeded phase, the verified canonical-missing drift
bound supplies the other part of the full runtime certificate.

Pass B (Lean): Reuse `lotz_maxLeadingLevel_eq_dim_iff`, the verified
`lotzMissingCanonicalReal_zero_of_full`, elementary `Nat.sub_le` and
Mathlib's `linarith`; avoid new probability assumptions. This candidate
only proves the essential *phase-change potential inequality* and target
vanishing. It does not yet claim the full runtime bound and is not promoted
until the user's paper-local Lean checks and transitive axiom audit pass.
-/

namespace ECRuntimeMOCO

/-- Potential for direct (non-stopping-time) additive drift toward the full
LOTZ front: the preseed deficit gets a penalty of `n+1`, so entering the
seeded phase cannot increase the potential. -/
noncomputable def lotzTwoPhasePotential {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if ECRuntime.allOnes n ∈ population then
    lotzMissingCanonicalReal population
  else ((n + 1 : Nat) : Real) + lotzFirstCanonicalRealDeficit population

/-- The seeded-phase missing-canonical potential never exceeds the
`n+1` penalty used in the unseeded phase. -/
theorem lotz_missingCanonicalReal_le_dim_succ {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    lotzMissingCanonicalReal population ≤ ((n + 1 : Nat) : Real) := by
  unfold lotzMissingCanonicalReal lotzMissingCanonicalCount
  exact_mod_cast (Nat.sub_le (n + 1) (lotzSeenCanonicalIndices population).card)

/-- A transition out of the unseeded phase loses at least as much
potential as the change in the first-canonical deficit, even when it
reaches the all-ones point. This is a pointwise, assumption-free bridge:
there is no independence or fixed hitting state hypothesis. -/
theorem lotz_twoPhasePotential_drop_ge_firstDeficit {n : Nat}
    (before after : Finset (ECRuntime.BitString n))
    (hbefore : ECRuntime.allOnes n ∉ before) :
    lotzFirstCanonicalRealDeficit before -
      lotzFirstCanonicalRealDeficit after ≤
    lotzTwoPhasePotential before - lotzTwoPhasePotential after := by
  classical
  by_cases hafter : ECRuntime.allOnes n ∈ after
  · have hmax : lotzMaxLeadingLevel after = n :=
      (lotz_maxLeadingLevel_eq_dim_iff after ⟨ECRuntime.allOnes n, hafter⟩).2 hafter
    have hzero : lotzFirstCanonicalRealDeficit after = 0 := by
      unfold lotzFirstCanonicalRealDeficit lotzFirstCanonicalDeficit
      simp [hmax]
    have hbound := lotz_missingCanonicalReal_le_dim_succ after
    simp only [lotzTwoPhasePotential, if_neg hbefore, if_pos hafter]
    rw [hzero]
    linarith
  · simp only [lotzTwoPhasePotential, if_neg hbefore, if_neg hafter]
    linarith

/-- The unified potential vanishes on the genuine complete Pareto front. -/
theorem lotz_twoPhasePotential_zero_of_full {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hfull : population ∈ lotzFullCanonicalTarget) :
    lotzTwoPhasePotential population = 0 := by
  have hones : ECRuntime.allOnes n ∈ population := by
    simpa only [canonicalLOTZ_full] using hfull n (le_refl n)
  simp only [lotzTwoPhasePotential, if_pos hones]
  exact lotzMissingCanonicalReal_zero_of_full population hfull

/-- The one-potential candidate is globally nonnegative, including on
invalid states; a later global drift certificate needs this hypothesis. -/
theorem lotz_twoPhasePotential_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzTwoPhasePotential population := by
  classical
  by_cases hones : ECRuntime.allOnes n ∈ population
  · simp only [lotzTwoPhasePotential, if_pos hones]
    unfold lotzMissingCanonicalReal
    exact Nat.cast_nonneg _
  · simp only [lotzTwoPhasePotential, if_neg hones]
    have hdeficit : 0 ≤ lotzFirstCanonicalRealDeficit population := by
      unfold lotzFirstCanonicalRealDeficit
      exact Nat.cast_nonneg _
    have hdim : (0 : Real) ≤ ((n + 1 : Nat) : Real) := Nat.cast_nonneg _
    linarith

end ECRuntimeMOCO
