import ECRuntimeMOCO.OneMinMaxUniformProgress

/-!
# M3 / E4, Stage 533: every incomplete OneMinMax archive can expand

The previous positive transition-mass theorems required a *specified*
represented level with a missing neighbor. Here finite interval connectivity
supplies that witness from *every* nonempty incomplete archive. The result
is a true uniform floor for the actual SEMO probability of adding a new
objective weight. The harmonic/tight runtime theorem remains open.
-/

namespace ECRuntimeMOCO

/-- Every nonempty subset of {0,...,n} that misses a value has an occupied
level adjacent to a missing level in at least one direction. -/
theorem finiteWeightSet_missing_adjacent (n : Nat) (weights : Finset Nat)
    (hnonempty : weights.Nonempty)
    (hmissing : ∃ j : Nat, j ≤ n ∧ j ∉ weights) :
    (∃ k : Nat, k < n ∧ k ∈ weights ∧ k + 1 ∉ weights) ∨
    (∃ k : Nat, 0 < k ∧ k ∈ weights ∧ k - 1 ∉ weights) := by
  classical
  by_contra hgap
  have hup : ∀ k : Nat, k < n → k ∈ weights →
      k + 1 ∈ weights := by
    intro k hk hmem
    by_contra hmiss
    exact hgap (Or.inl ⟨k, hk, hmem, hmiss⟩)
  have hdown : ∀ k : Nat, 0 < k → k ∈ weights →
      k - 1 ∈ weights := by
    intro k hk hmem
    by_contra hmiss
    exact hgap (Or.inr ⟨k, hk, hmem, hmiss⟩)
  have hzero_of_mem : ∀ k : Nat, k ∈ weights → 0 ∈ weights := by
    intro k
    induction k with
    | zero => intro hk; exact hk
    | succ k ih =>
        intro hk
        apply ih
        simpa using hdown (k + 1) (by omega) hk
  obtain ⟨k, hk⟩ := hnonempty
  have hzero : 0 ∈ weights := hzero_of_mem k hk
  have hall : ∀ j : Nat, j ≤ n → j ∈ weights := by
    intro j
    induction j with
    | zero => intro _; exact hzero
    | succ j ih =>
        intro hj
        exact hup j (by omega) (ih (by omega))
  obtain ⟨j, hj, hnot⟩ := hmissing
  exact hnot (hall j hj)

/-- From ANY nonempty weight-unique archive missing at least one objective
level, the total actual SEMO transition probability for discovering a new
OneMinMax value has a dimension-only lower bound. -/
theorem oneMinMax_expansion_ge_uniform_of_incomplete {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hnonempty : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  classical
  have hweights : (representedWeights population).Nonempty := by
    obtain ⟨parent, hp⟩ := hnonempty
    exact ⟨ECRuntime.oneCount parent,
      Finset.mem_image.mpr ⟨parent, hp, rfl⟩⟩
  rcases finiteWeightSet_missing_adjacent n (representedWeights population)
      hweights hmissing with ⟨k, hk, hrep, hnot⟩ | ⟨k, hk, hrep, hnot⟩
  · exact oneMinMax_expansion_ge_uniform_of_upper_gap
      population k hk hunique hrep hnot
  · exact oneMinMax_expansion_ge_uniform_of_lower_gap
      population k hk hunique hrep hnot

/-- For positive dimension, incomplete coverage gives a *strictly positive*
probability of improving the OneMinMax archive in one SEMO generation. -/
theorem oneMinMax_expansion_pos_of_incomplete {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hnonempty : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population)
    (hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population) :
    0 < oneMinMaxExpansionMass population := by
  have hfloor : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) := by
    have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
    positivity
  exact lt_of_lt_of_le hfloor
    (oneMinMax_expansion_ge_uniform_of_incomplete
      population hnonempty hunique hmissing)

end ECRuntimeMOCO
