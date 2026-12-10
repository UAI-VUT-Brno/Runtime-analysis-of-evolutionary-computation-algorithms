import ECRuntimeMOCO.OneMinMaxArchiveBound

/-!
# M3 / E4, Stage 528: a population-independent OneMinMax progress floor

The accepted OneMinMax archive stores at most n+1 distinct weights. This
converts the previously proved single-parent expansion probability into a
lower bound independent of the current genotype population. It is the
necessary uniform-drift input to a first upper runtime estimate; the sharper
harmonic argument and the matching lower bound of the 2020 paper are open.
-/

namespace ECRuntimeMOCO

/-- A nonempty weight-unique OneMinMax population has at least as much
probability per uniform parent/bit choice as the worst case with n+1 parents.
The positive-dimension assumption is mathematically necessary. -/
theorem oneMinMax_uniform_choice_floor {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hnonempty : population.Nonempty)
    (hunique : oneMinMaxWeightUnique population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      1 / ((population.card : Real) * (n : Real)) := by
  have hcard := oneMinMaxWeightUnique_card_le population hunique
  have hcard_pos : 0 < population.card := Finset.card_pos.mpr hnonempty
  have hnr : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hcpos : (0 : Real) < (population.card : Real) := by
    exact_mod_cast hcard_pos
  have hnplus : (0 : Real) < ((n + 1 : Nat) : Real) := by
    exact_mod_cast Nat.zero_lt_succ n
  have hden_small : 0 < (population.card : Real) * (n : Real) :=
    mul_pos hcpos hnr
  have hden_big : 0 < ((n + 1 : Nat) : Real) * (n : Real) :=
    mul_pos hnplus hnr
  have hden_le : (population.card : Real) * (n : Real) ≤
      ((n + 1 : Nat) : Real) * (n : Real) := by
    apply mul_le_mul_of_nonneg_right _ hnr.le
    exact_mod_cast hcard
  apply (div_le_div_iff₀ hden_big hden_small).2
  simpa only [one_mul] using hden_le

/-- If any represented weight has a missing upper neighbor, the entire
one-step SEMO improvement event has the population-independent floor. -/
theorem oneMinMax_expansion_ge_uniform_of_upper_gap {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hunique : oneMinMaxWeightUnique population)
    (hrep : k ∈ representedWeights population)
    (hmissing : k + 1 ∉ representedWeights population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  classical
  obtain ⟨parent, hp, _⟩ := Finset.mem_image.mp hrep
  have hn : 0 < n := by omega
  have hfloor := oneMinMax_uniform_choice_floor population
    hn ⟨parent, hp⟩ hunique
  exact le_trans hfloor
    (oneMinMaxExpansionMass_ge_of_upper_gap population k hk hrep hmissing)

/-- Identical bound when some represented weight has a missing lower
neighbor; the archive's population size does not enter the bound. -/
theorem oneMinMax_expansion_ge_uniform_of_lower_gap {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : 0 < k)
    (hunique : oneMinMaxWeightUnique population)
    (hrep : k ∈ representedWeights population)
    (hmissing : k - 1 ∉ representedWeights population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      oneMinMaxExpansionMass population := by
  classical
  obtain ⟨parent, hp, hw⟩ := Finset.mem_image.mp hrep
  have hkn : k ≤ n := by
    rw [← hw]
    exact ECRuntime.oneCount_le parent
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hfloor := oneMinMax_uniform_choice_floor population
    hn ⟨parent, hp⟩ hunique
  exact le_trans hfloor
    (oneMinMaxExpansionMass_ge_of_lower_gap population k hk hrep hmissing)

end ECRuntimeMOCO
