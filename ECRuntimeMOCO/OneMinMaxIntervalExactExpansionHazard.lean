import ECRuntimeMOCO.OneMinMaxExactBoundaryExpansion
import ECRuntimeMOCO.OneMinMaxIntervalEndpointNumerator
import ECRuntimeMOCO.OneMinMaxBoundaryOccupancyFormula
import ECRuntimeMOCO.OneMinMaxMissingPotential
import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3 / Proof 67: exact actual-SEMO expansion hazard on interval archives

Pass A (mathematical): For a weight-unique nonempty archive P whose
represented weights are precisely [lo,hi], the actual SEMO parent/bit
choices expand the objective front exactly when the mutation reaches an
unrepresented neighboring weight (certified Proof 66). The missing-neighbor
coordinate numerator is n-hi+lo, exactly m=n+1-card([lo,hi]); the two
outward endpoints are the only contributors (Proof 67 endpoint candidate).
Weight uniqueness makes the parent-to-weight map injective. Transport the
integer endpoint formula through this bijection into the *genuine* parent
sum, then use the already verified boundary occupancy identity. Thus

  Pr(expansion | P) = m / (card(P)*n) = m / (n*(n+1-m)).

This is an equality of genuine one-step SEMO transition probabilities,
not a lower bound and not a claim of independent waiting times. It requires
n>0, nonempty/unique archive and the source's singleton-reachable interval
condition. The all-time interval invariant and the expected-time lower-bound
recurrence are separate future obligations.

Pass B: Reuse verified `oneMinMaxExpansionMass_eq_allBoundaryChoiceMass`,
`oneMinMax_allBoundaryChoiceMass_eq_occupancy`,
`oneMinMaxWeightUnique_card_eq`, Mathlib `Finset.sum_image`, and the new
endpoint numerator after independent HPC verification. This candidate is
not promoted and is not counted as an obligation closure until it passes
compilation, frozen theorem types, and transitive axiom audit.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- On a unique-weight interval archive, exact expansion probability uses
its actual parent count rather than a hypothetical fixed population size. -/
theorem oneMinMax_interval_expansion_probability {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population)
    (hinterval : oneMinMaxIntervalWeights population)
    (_hn : 0 < n) :
    oneMinMaxExpansionMass population =
      (oneMinMaxMissingCount population : Real) /
        ((population.card : Real) * (n : Real)) := by
  classical
  obtain ⟨lo, hi, hlohi, hhin, hweights⟩ := hinterval
  let up : ECRuntime.BitString n → Nat := fun p =>
    if ECRuntime.oneCount p + 1 ∉ representedWeights population
    then n - ECRuntime.oneCount p else 0
  let down : ECRuntime.BitString n → Nat := fun p =>
    if ECRuntime.oneCount p - 1 ∉ representedWeights population
    then ECRuntime.oneCount p else 0
  let denom : Real := (population.card : Real) * (n : Real)
  let total : Nat := population.sum (fun p => up p + down p)
  have hgeom :
      (∑ k ∈ representedWeights population,
          if k + 1 ∉ representedWeights population then n - k else 0) +
      (∑ k ∈ representedWeights population,
          if k - 1 ∉ representedWeights population then k else 0) =
      oneMinMaxMissingCount population := by
    simp only [hweights, oneMinMaxMissingCount]
    exact oneMinMax_interval_boundary_numerator n lo hi hlohi hhin
  have hu :
      (∑ k ∈ representedWeights population,
          if k + 1 ∉ representedWeights population then n - k else 0) =
      ∑ p ∈ population, up p := by
    change (∑ k ∈ population.image ECRuntime.oneCount,
          if k + 1 ∉ representedWeights population then n - k else 0) =
      ∑ p ∈ population,
          if ECRuntime.oneCount p + 1 ∉ representedWeights population
          then n - ECRuntime.oneCount p else 0
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact hunique hp hq heq
  have hd :
      (∑ k ∈ representedWeights population,
          if k - 1 ∉ representedWeights population then k else 0) =
      ∑ p ∈ population, down p := by
    change (∑ k ∈ population.image ECRuntime.oneCount,
          if k - 1 ∉ representedWeights population then k else 0) =
      ∑ p ∈ population,
          if ECRuntime.oneCount p - 1 ∉ representedWeights population
          then ECRuntime.oneCount p else 0
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact hunique hp hq heq
  rw [hu, hd] at hgeom
  have htotal : total = oneMinMaxMissingCount population := by
    dsimp [total]
    simpa only [Finset.sum_add_distrib] using hgeom
  have hbranch (b : Prop) [Decidable b] (x : Nat) :
      (if b then (x : Real) / denom else 0) =
      (((if b then x else 0 : Nat) : Real) / denom) := by
    by_cases hb : b <;> simp [hb]
  have hpoint (p : ECRuntime.BitString n) :
      (if ECRuntime.oneCount p + 1 ∉ representedWeights population
        then ((n - ECRuntime.oneCount p : Nat) : Real) / denom else 0) +
      (if ECRuntime.oneCount p - 1 ∉ representedWeights population
        then (ECRuntime.oneCount p : Real) / denom else 0) =
          ((up p + down p : Nat) : Real) / denom := by
    rw [hbranch, hbranch, ← add_div, ← Nat.cast_add]
  have hmass : oneMinMaxAllBoundaryChoiceMass population =
      (total : Real) / denom := by
    rw [oneMinMax_allBoundaryChoiceMass_eq_occupancy]
    calc
      (∑ p ∈ population,
        ((if ECRuntime.oneCount p + 1 ∉ representedWeights population
          then ((n - ECRuntime.oneCount p : Nat) : Real) /
            ((population.card : Real) * (n : Real)) else 0) +
         (if ECRuntime.oneCount p - 1 ∉ representedWeights population
          then (ECRuntime.oneCount p : Real) /
            ((population.card : Real) * (n : Real)) else 0))) =
          ∑ p ∈ population, (((up p + down p : Nat) : Real) / denom) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hpoint p
      _ = (total : Real) / denom := by
        dsimp [total]
        rw [← Finset.sum_div]
        simp only [Nat.cast_sum]
  calc
    oneMinMaxExpansionMass population =
        oneMinMaxAllBoundaryChoiceMass population :=
      oneMinMaxExpansionMass_eq_allBoundaryChoiceMass population
    _ = (total : Real) / denom := hmass
    _ = (oneMinMaxMissingCount population : Real) /
        ((population.card : Real) * (n : Real)) := by
      rw [htotal]

/-- Equivalent exact expansion probability in terms of missing weights m:
there are exactly n+1-m selectable parents in a weight-unique archive. -/
theorem oneMinMax_interval_expansion_probability_missing {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population)
    (hinterval : oneMinMaxIntervalWeights population)
    (hn : 0 < n) :
    oneMinMaxExpansionMass population =
      (oneMinMaxMissingCount population : Real) /
        (((n + 1 - oneMinMaxMissingCount population : Nat) : Real) *
          (n : Real)) := by
  have _hcard : population.card ≤ n + 1 :=
    oneMinMaxWeightUnique_card_le population hunique
  have hcardEq :
      n + 1 - oneMinMaxMissingCount population = population.card := by
    have _himage := oneMinMaxWeightUnique_card_eq population hunique
    unfold oneMinMaxMissingCount
    omega
  calc
    oneMinMaxExpansionMass population =
        (oneMinMaxMissingCount population : Real) /
          ((population.card : Real) * (n : Real)) :=
      oneMinMax_interval_expansion_probability population hunique hinterval hn
    _ = (oneMinMaxMissingCount population : Real) /
        (((n + 1 - oneMinMaxMissingCount population : Nat) : Real) *
          (n : Real)) := by rw [hcardEq]

end ECRuntimeMOCO
