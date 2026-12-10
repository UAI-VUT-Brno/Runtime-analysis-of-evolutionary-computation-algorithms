import ECRuntimeMOCO.OneMinMaxMissingPotential
import ECRuntime.FitnessLevel

/-!
# M3 / Proof 59: exact harmonic change under actual SEMO selection

Pass A: OneMinMax environmental selection either rejects an offspring whose
weight is represented or accepts an unseen weight, reducing missing count by
exactly one. Thus for a fresh offspring the harmonic potential H_m decreases
by exactly 1/m, with m > 0. In the rejected case there is no decrease.
This is the skip-free identity needed to translate the actual stochastic
missing-level drift floor (candidate M3-B4e) into a *constant harmonic*
expected drift. It is about the true `semoSelect`, not a proxy Markov chain.

Pass B: reuse the certified OneMinMax reject/fresh lemmas and Mathlib's
`harmonic_succ` through `ECRuntime.harmonicReal`. No new axioms or assumed
one-step success probabilities. This module is a CANDIDATE until all external
compilation, exact-type, and transitive axiom checks pass.
-/

namespace ECRuntimeMOCO

/-- The actual selector either preserves the number of missing levels or
reduces it by precisely one. -/
theorem oneMinMaxMissingCount_select_eq_or_drop_one {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    oneMinMaxMissingCount (semoSelect oneMinMax population child) =
        oneMinMaxMissingCount population ∨
    oneMinMaxMissingCount (semoSelect oneMinMax population child) + 1 =
        oneMinMaxMissingCount population := by
  classical
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · left
    obtain ⟨old, hold, hw⟩ := Finset.mem_image.mp hseen
    rw [oneMinMaxPopulation_rejects_existing_weight population child
      ⟨old, hold, hw⟩]
  · right
    exact oneMinMaxMissingCount_select_fresh population child hseen

/-- Harmonic change on the discovery of a new objective weight: exactly
one reciprocal of the pre-step missing-level count, never an unjustified
independent-hazard approximation. -/
theorem oneMinMax_harmonic_drop_fresh {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hnew : ECRuntime.oneCount child ∉ representedWeights population) :
    ECRuntime.harmonicReal (oneMinMaxMissingCount population) -
      ECRuntime.harmonicReal
        (oneMinMaxMissingCount (semoSelect oneMinMax population child)) =
      (1 : Real) / (oneMinMaxMissingCount population : Real) := by
  have hstep := oneMinMaxMissingCount_select_fresh population child hnew
  let m := oneMinMaxMissingCount (semoSelect oneMinMax population child)
  have hm : oneMinMaxMissingCount population = m + 1 := by
    dsimp [m]
    omega
  rw [hm]
  simp only [ECRuntime.harmonicReal, harmonic_succ]
  -- `harmonic_succ` is a rational identity; push its real cast to the end.
  push_cast
  ring

end ECRuntimeMOCO
