import ECRuntimeMOCO.OneMinMaxLowerBoundaryAccess

/-!
# M3, Stage 498: existence of a successful legal SEMO choice

This is the missing existential step between 'a suitable bit exists'
and a transition event that increases OneMinMax archive coverage.
It uses the actual genotype-level SEMOChoice structure, not just an
objective-vector update.  The probability of selecting the choice under
the uniform SEMO kernel and the harmonic waiting-time bound remain open.
-/

namespace ECRuntimeMOCO

/-- If weight `k` is represented, `k < n`, and `k+1` is missing, a legal
uniform-SEMO parent/coordinate choice increases archive coverage by one. -/
theorem exists_oneMinMax_upper_expansion_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hrep : k ∈ representedWeights population)
    (hmissing : k + 1 ∉ representedWeights population) :
    ∃ choice : SEMOChoice population,
      (representedWeights
        (oneMinMaxPopulationStep population choice)).card =
          (representedWeights population).card + 1 := by
  classical
  obtain ⟨x, hx, hw⟩ := Finset.mem_image.mp hrep
  have hlt : ECRuntime.oneCount x < n := by
    simpa [hw] using hk
  obtain ⟨i, hi⟩ := exists_zero_coordinate_of_oneCount_lt x hlt
  let choice : SEMOChoice population := ⟨x, hx, i⟩
  refine ⟨choice, ?_⟩
  apply oneMinMax_step_card_succ_of_fresh_upper_neighbor
  · exact hi
  · simpa [choice, hw] using hmissing

/-- The dual statement: a represented positive weight with a missing lower
neighbor admits a legal SEMO choice increasing coverage by one. -/
theorem exists_oneMinMax_lower_expansion_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : 0 < k)
    (hrep : k ∈ representedWeights population)
    (hmissing : k - 1 ∉ representedWeights population) :
    ∃ choice : SEMOChoice population,
      (representedWeights
        (oneMinMaxPopulationStep population choice)).card =
          (representedWeights population).card + 1 := by
  classical
  obtain ⟨x, hx, hw⟩ := Finset.mem_image.mp hrep
  have hpos : 0 < ECRuntime.oneCount x := by
    simpa [hw] using hk
  obtain ⟨i, hi⟩ := exists_true_coordinate_of_oneCount_pos x hpos
  let choice : SEMOChoice population := ⟨x, hx, i⟩
  refine ⟨choice, ?_⟩
  apply oneMinMax_step_card_succ_of_fresh_lower_neighbor
  · exact hi
  · simpa [choice, hw] using hmissing

end ECRuntimeMOCO
