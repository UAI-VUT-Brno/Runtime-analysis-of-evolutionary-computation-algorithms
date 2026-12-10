import ECRuntimeMOCO.OneMinMaxTransitionProbability

/-!
# M3, Stage 508: actual probability mass of a successful SEMO expansion

The preceding one-parent/one-bit lower bound is upgraded to the probability
of the *whole event* of increasing the represented OneMinMax weight count.
This is the process-level progress event required by a fitness-level runtime
argument. The eventual harmonic waiting-time sum remains unproved.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Total outgoing uniform-SEMO weight assigned to populations that have
exactly one more represented OneMinMax weight than the present population. -/
noncomputable def oneMinMaxExpansionMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if (representedWeights next).card =
        (representedWeights population).card + 1 then
      semoTransitionWeight oneMinMax population next else 0

/-- One successful archive transition contributes its entire nonnegative
mass to the event of increasing represented-weight coverage. -/
theorem oneMinMaxExpansionMass_ge_successful_next {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hcard : (representedWeights next).card =
        (representedWeights population).card + 1) :
    semoTransitionWeight oneMinMax population next ≤
      oneMinMaxExpansionMass population := by
  classical
  unfold oneMinMaxExpansionMass
  have hsingle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun next : Finset (ECRuntime.BitString n) =>
      if (representedWeights next).card =
          (representedWeights population).card + 1 then
        semoTransitionWeight oneMinMax population next else 0)
    (fun next _ => by
      split_ifs
      · exact semoTransitionWeight_nonneg oneMinMax population next
      · exact le_refl 0)
    (Finset.mem_univ next)
  simpa only [if_pos hcard] using hsingle

/-- Every missing upper neighbor of an existing OneMinMax level yields a
positive quantitative *event* bound, not merely a chosen outcome bound. -/
theorem oneMinMaxExpansionMass_ge_of_upper_gap {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hrep : k ∈ representedWeights population)
    (hmissing : k + 1 ∉ representedWeights population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  obtain ⟨next, hcard, hprob⟩ :=
    oneMinMax_upper_expansion_transition_lower
      population k hk hrep hmissing
  exact le_trans hprob
    (oneMinMaxExpansionMass_ge_successful_next population next hcard)

/-- The same event-level bound follows from a missing lower neighbor. -/
theorem oneMinMaxExpansionMass_ge_of_lower_gap {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : 0 < k)
    (hrep : k ∈ representedWeights population)
    (hmissing : k - 1 ∉ representedWeights population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  obtain ⟨next, hcard, hprob⟩ :=
    oneMinMax_lower_expansion_transition_lower
      population k hk hrep hmissing
  exact le_trans hprob
    (oneMinMaxExpansionMass_ge_successful_next population next hcard)

end ECRuntimeMOCO
