import ECRuntimeMOCO.OneMinMaxBoundaryGapGeometry
import ECRuntimeMOCO.OneMinMaxGuardedRuntime
import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3 / Proof 58: critical-path actual-SEMO missing-level hazard

Pass A (mathematical).  Let S be the represented objective weights.  On a
nonempty, weight-unique SEMO archive, `oneCount` bijects the selected parents
with S.  The independently certified finite boundary-gap inequality says
that the sum of *all* upward and downward missing-neighbor coordinate
multiplicities is at least `n+1-|S|`.  The exact (already certified)
all-parent occupancy identity divides this sum by the genuine SEMO parent
and bit-choice denominator `|P|*n`.  Because the disjoint boundary choices
are actual improving choices, this mass is at most the true expected decrease
of the number of missing objective levels.  Thus, with m=n+1-|S|,

  drift_missing(P) >= m/(|P|*n) >= m/((n+1)*n).

The first inequality retains the actual current parent count.  The second
uses the certified OneMinMax weight-unique archive invariant and is the
hazard floor needed for a harmonic drift potential.  These statements do
not themselves establish a hitting-time theorem or the matching lower
bound in the source paper.

Pass B (Lean).  Reuse `finiteWeights_boundaryMultiplicities_ge_missing`,
`Finset.sum_image`, the verified occupancy identity, the true SEMO drift
bridge, and `oneMinMaxWeightUnique_card_le`.  No assumptions about interval
closure or independence of mutation choices.  Both theorems in this module
are CANDIDATES until independent build, exact-type, and transitive axiom
checks succeed.  Do not import them into a promoted facade prematurely.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- The actual SEMO expected missing-level drift is at least the number of
unrepresented objective weights divided by the *current* parent count and
the bit dimension.  This is an algorithm-specific result, not a conditional
assumption of a hazard inequality. -/
theorem oneMinMaxMissingReal_drift_ge_missing_over_population {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hunique : oneMinMaxWeightUnique population)
    (hn : 0 < n) :
    (oneMinMaxMissingCount population : Real) /
      ((population.card : Real) * (n : Real)) ≤
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population := by
  classical
  let up : ECRuntime.BitString n → Nat := fun p =>
    if ECRuntime.oneCount p + 1 ∉ representedWeights population
    then n - ECRuntime.oneCount p else 0
  let down : ECRuntime.BitString n → Nat := fun p =>
    if ECRuntime.oneCount p - 1 ∉ representedWeights population
    then ECRuntime.oneCount p else 0
  let denom : Real := (population.card : Real) * (n : Real)
  have hw : (representedWeights population).Nonempty := by
    obtain ⟨p, hp⟩ := hpop
    exact ⟨ECRuntime.oneCount p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hgeom := finiteWeights_boundaryMultiplicities_ge_missing
    n (representedWeights population) hw
      (representedWeights_subset_range population)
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
  -- Name the Nat-valued total explicitly.  In a cast such as
  -- `((∑ p ∈ population, ... : Nat) : Real)`, Lean can parse the
  -- annotation outside the binder scope and reject the bound `p`.
  -- Proof 61 also found binder scope ambiguous in a `let` using `∑ q ∈`.
  -- An explicit `Finset.sum` lambda avoids this parser issue altogether.
  let boundaryTotal : Nat := population.sum (fun q => up q + down q)
  have hnat : oneMinMaxMissingCount population ≤ boundaryTotal := by
    dsimp [boundaryTotal]
    simpa only [oneMinMaxMissingCount, Finset.sum_add_distrib]
      using hgeom
  have hden : 0 < denom := by
    have hcard : 0 < population.card := Finset.card_pos.mpr hpop
    dsimp [denom]
    have hcardReal : (0 : Real) < population.card := by exact_mod_cast hcard
    have hnReal : (0 : Real) < n := by exact_mod_cast hn
    positivity
  -- Extract an indicator from a common denominator, without letting
  -- `simp` normalize opposite `∈`/`∉` if-branches differently.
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
      (boundaryTotal : Real) / denom := by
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
      _ = (boundaryTotal : Real) / denom := by
        dsimp [boundaryTotal]
        -- Here the sum of quotients is on the left: use the reverse
        -- direction, then transport the cast through the finite sum.
        rw [← Finset.sum_div]
        simp only [Nat.cast_sum]
  have hreal : (oneMinMaxMissingCount population : Real) ≤
      (boundaryTotal : Real) := by
    exact_mod_cast hnat
  calc
    (oneMinMaxMissingCount population : Real) /
        ((population.card : Real) * (n : Real)) ≤
      (boundaryTotal : Real) / denom := by
        dsimp [denom]
        exact div_le_div_of_nonneg_right hreal (le_of_lt hden)
    _ = oneMinMaxAllBoundaryChoiceMass population := hmass.symm
    _ ≤ oneMinMaxExpansionMass population :=
      oneMinMaxExpansionMass_ge_all_boundary_choices population
    _ ≤ ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxMissingReal population :=
      oneMinMaxMissingReal_drift_ge_expansion population hpop hn

/-- Uniform version for any valid OneMinMax SEMO population.  The stronger
current-parent-count inequality above is proved first; no fictitious
fixed-population sampling model is introduced. -/
theorem oneMinMaxMissingReal_drift_ge_missing_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population) :
    (oneMinMaxMissingCount population : Real) /
      (((n + 1 : Nat) : Real) * (n : Real)) ≤
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population := by
  have hcard := oneMinMaxWeightUnique_card_le population hvalid.2
  have hrealCard : (population.card : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hcard
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hpCard : (0 : Real) < (population.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hvalid.1)
  have hsmall : 0 < (population.card : Real) * (n : Real) := by positivity
  have hlarge : 0 < ((n + 1 : Nat) : Real) * (n : Real) := by positivity
  have hdenom : (population.card : Real) * (n : Real) ≤
      ((n + 1 : Nat) : Real) * (n : Real) :=
    mul_le_mul_of_nonneg_right hrealCard (le_of_lt hnReal)
  have hnonneg : 0 ≤ (oneMinMaxMissingCount population : Real) := by positivity
  have hfrac : (oneMinMaxMissingCount population : Real) /
      (((n + 1 : Nat) : Real) * (n : Real)) ≤
      (oneMinMaxMissingCount population : Real) /
        ((population.card : Real) * (n : Real)) := by
    apply (div_le_div_iff₀ hlarge hsmall).2
    exact mul_le_mul_of_nonneg_left hdenom hnonneg
  exact hfrac.trans
    (oneMinMaxMissingReal_drift_ge_missing_over_population
      population hvalid.1 hvalid.2 hn)

end ECRuntimeMOCO
