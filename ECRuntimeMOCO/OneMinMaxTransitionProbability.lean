import ECRuntimeMOCO.OneMinMaxFreshNeighborChoice
import ECRuntimeMOCO.SEMOUniformKernelNormalization

/-!
# M3, Stage 503: quantitative uniform-SEMO expansion probability

A legal parent/bit choice has exactly 1 / (|P| n) probability, for positive
n and a nonempty genotype population P. A transition to any particular
resulting archive collects at least that choice's probability. This bridges
the deterministic missing-weight witness to the *actual* uniform SEMO
transition matrix, the step needed before harmonic-time analysis.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every prescribed parent/coordinate selection contributes its uniform
mass to the exact transition weight of the resulting population. -/
theorem semoTransitionWeight_ge_prescribed_choice {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      semoTransitionWeight fitness population
        (semoStep fitness population choice) := by
  classical
  unfold semoTransitionWeight
  calc
    1 / ((population.card : Real) * (n : Real)) =
        (if semoSelect fitness population
              (oneBitOffspring choice.parent choice.flip_index) =
            semoStep fitness population choice then
          1 / ((population.card : Real) * (n : Real)) else 0) := by
      simp [semoStep]
    _ ≤ ∑ index : Fin n,
          (if semoSelect fitness population
                (oneBitOffspring choice.parent index) =
              semoStep fitness population choice then
            1 / ((population.card : Real) * (n : Real)) else 0) := by
      exact Finset.single_le_sum
        (s := Finset.univ)
        (f := fun index : Fin n =>
          if semoSelect fitness population
              (oneBitOffspring choice.parent index) =
              semoStep fitness population choice then
            1 / ((population.card : Real) * (n : Real)) else 0)
        (fun index _ => by split_ifs <;> positivity)
        (Finset.mem_univ choice.flip_index)
    _ ≤ ∑ parent ∈ population, ∑ index : Fin n,
          (if semoSelect fitness population
                (oneBitOffspring parent index) =
              semoStep fitness population choice then
            1 / ((population.card : Real) * (n : Real)) else 0) := by
      exact Finset.single_le_sum
        (s := population)
        (f := fun parent : ECRuntime.BitString n =>
          ∑ index : Fin n,
            if semoSelect fitness population
                (oneBitOffspring parent index) =
                semoStep fitness population choice then
              1 / ((population.card : Real) * (n : Real)) else 0)
        (fun parent _ => by
          apply Finset.sum_nonneg
          intro index _
          split_ifs <;> positivity)
        choice.parent_mem

/-- A missing next weight has an actual outgoing transition that expands
OneMinMax coverage, with at least one uniform parent/coordinate mass. -/
theorem oneMinMax_upper_expansion_transition_lower {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hrep : k ∈ representedWeights population)
    (hmissing : k + 1 ∉ representedWeights population) :
    ∃ next : Finset (ECRuntime.BitString n),
      (representedWeights next).card =
        (representedWeights population).card + 1 ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight oneMinMax population next := by
  obtain ⟨choice, hcard⟩ :=
    exists_oneMinMax_upper_expansion_choice population k hk hrep hmissing
  refine ⟨oneMinMaxPopulationStep population choice, hcard, ?_⟩
  exact semoTransitionWeight_ge_prescribed_choice oneMinMax population choice

/-- Identical quantitative progress guarantee at the lower boundary. -/
theorem oneMinMax_lower_expansion_transition_lower {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : 0 < k)
    (hrep : k ∈ representedWeights population)
    (hmissing : k - 1 ∉ representedWeights population) :
    ∃ next : Finset (ECRuntime.BitString n),
      (representedWeights next).card =
        (representedWeights population).card + 1 ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight oneMinMax population next := by
  obtain ⟨choice, hcard⟩ :=
    exists_oneMinMax_lower_expansion_choice population k hk hrep hmissing
  refine ⟨oneMinMaxPopulationStep population choice, hcard, ?_⟩
  exact semoTransitionWeight_ge_prescribed_choice oneMinMax population choice

end ECRuntimeMOCO
