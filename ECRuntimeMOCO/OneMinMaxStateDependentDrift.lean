import ECRuntimeMOCO.OneMinMaxConcreteDrift
import ECRuntimeMOCO.OneMinMaxPopulationSensitiveRuntime

/-!
# M3 / Covantes Osuna et al. (2020), Stage 588

The genuine SEMO mutation probability contains the *current* population
cardinality, not always its worst-case bound n+1. We keep that factor in a
local expansion-event and drift theorem, opening a state-dependent runtime
analysis rather than immediately replacing it by n+1.
-/

namespace ECRuntimeMOCO

/-- From any nonempty archive missing a OneMinMax weight, the actual total
one-step discovery probability is at least 1/(|population| n). The result
holds even without the weight-uniqueness invariant: an occupied weight next
to a gap supplies one legal parent and one one-bit mutation. -/
theorem oneMinMax_expansion_ge_current_population_card {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hnonempty : population.Nonempty)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  classical
  have hweights : (representedWeights population).Nonempty := by
    obtain ⟨parent, hp⟩ := hnonempty
    exact ⟨ECRuntime.oneCount parent,
      Finset.mem_image.mpr ⟨parent, hp, rfl⟩⟩
  rcases finiteWeightSet_missing_adjacent
      n (representedWeights population) hweights hmissing with
      ⟨k, hk, hrep, hnot⟩ | ⟨k, hk, hrep, hnot⟩
  · exact oneMinMaxExpansionMass_ge_of_upper_gap
      population k hk hrep hnot
  · exact oneMinMaxExpansionMass_ge_of_lower_gap
      population k hk hrep hnot

/-- Current-cardinality lower bound on the real-valued missing-weight drift
for the actual SEMO stochastic transition matrix. This is an exact
state-dependent improvement over the uniform drift floor on valid states. -/
theorem oneMinMaxMissingReal_drift_ge_current_population_card {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hnonempty : population.Nonempty)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxMissingReal population := by
  exact (oneMinMax_expansion_ge_current_population_card
    population hnonempty hmissing).trans
      (oneMinMaxMissingReal_drift_ge_expansion population hnonempty hn)

end ECRuntimeMOCO
