import ECRuntimeMOCO.CovantesOsunaEtAl2020
import ECRuntimeMOCO.SEMOUniformKernel

/-!
# M3 proof candidates: OneMinMax Pareto geometry and SEMO

For OneMinMax, weak domination of genotypes is exactly equality of Hamming
weight, and no genotype strictly dominates another. This supplies the crucial
archive-geometry layer of the tight SEMO runtime analysis. It does not yet
establish the stochastic upper or lower runtime bounds of Theorem 2.4.
-/

namespace ECRuntimeMOCO

/-- Equal Hamming weights are equivalent to equal OneMinMax objective vectors. -/
theorem oneMinMax_eq_iff_oneCount_eq {n : Nat}
    (x y : ECRuntime.BitString n) :
    oneMinMax x = oneMinMax y ↔
      ECRuntime.oneCount x = ECRuntime.oneCount y := by
  constructor
  · intro h
    exact congrArg Prod.snd h
  · intro h
    have hx := ECRuntime.oneCount_add_zeroCount x
    have hy := ECRuntime.oneCount_add_zeroCount y
    apply Prod.ext
    · change ECRuntime.zeroCount x = ECRuntime.zeroCount y
      omega
    · exact h

/-- Under OneMinMax, a genotype weakly dominates another precisely when
both have the same Hamming weight. -/
theorem oneMinMax_weakDominates_iff {n : Nat}
    (x y : ECRuntime.BitString n) :
    weakDominates (oneMinMax x) (oneMinMax y) ↔
      ECRuntime.oneCount x = ECRuntime.oneCount y := by
  constructor
  · intro h
    rcases h with ⟨hz, ho⟩
    change ECRuntime.zeroCount y ≤ ECRuntime.zeroCount x at hz
    change ECRuntime.oneCount y ≤ ECRuntime.oneCount x at ho
    have hx := ECRuntime.oneCount_add_zeroCount x
    have hy := ECRuntime.oneCount_add_zeroCount y
    omega
  · intro h
    have hx := ECRuntime.oneCount_add_zeroCount x
    have hy := ECRuntime.oneCount_add_zeroCount y
    constructor
    · change ECRuntime.zeroCount y ≤ ECRuntime.zeroCount x
      omega
    · change ECRuntime.oneCount y ≤ ECRuntime.oneCount x
      omega

/-- Every OneMinMax genotype represents a Pareto-optimal objective vector:
strict domination between any two achievable OneMinMax values is impossible. -/
theorem oneMinMax_no_strictDominance {n : Nat}
    (x y : ECRuntime.BitString n) :
    ¬ strictDominates (oneMinMax x) (oneMinMax y) := by
  intro h
  have hones := (oneMinMax_weakDominates_iff x y).mp h.1
  have heq := (oneMinMax_eq_iff_oneCount_eq x y).mpr hones
  exact h.2 heq

/-- For OneMinMax, any archived genotype with the child's weight causes
SEMO to reject the child as a duplicate objective vector. -/
theorem oneMinMaxPopulation_rejects_existing_weight {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ∃ parent ∈ population,
      ECRuntime.oneCount parent = ECRuntime.oneCount child) :
    semoSelect oneMinMax population child = population := by
  apply semoSelect_rejected
  rcases h with ⟨parent, hp, hw⟩
  exact ⟨parent, hp, (oneMinMax_weakDominates_iff parent child).mpr hw⟩

/-- If the offspring has a previously unseen Hamming weight, SEMO accepts it. -/
theorem oneMinMaxPopulation_accepts_new_weight {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ECRuntime.oneCount child ∉ representedWeights population) :
    child ∈ semoSelect oneMinMax population child := by
  apply semoSelect_child_mem
  rintro ⟨parent, hp, hdom⟩
  have hw := (oneMinMax_weakDominates_iff parent child).mp hdom
  apply h
  exact Finset.mem_image.mpr ⟨parent, hp, hw⟩


/-- Under OneMinMax, the set of represented weights is monotone under
SEMO environmental selection, even when the offspring is rejected. -/
theorem oneMinMaxPopulation_weights_monotone {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights population ⊆
      representedWeights (semoSelect oneMinMax population child) := by
  classical
  by_cases h : ∃ parent ∈ population,
      weakDominates (oneMinMax parent) (oneMinMax child)
  · intro k hk
    simpa [semoSelect, h] using hk
  · intro k hk
    obtain ⟨parent, hp, hw⟩ := Finset.mem_image.mp hk
    apply Finset.mem_image.mpr
    refine ⟨parent, ?_, hw⟩
    simp [semoSelect, h, hp, oneMinMax_no_strictDominance]

/-- Both endpoint Hamming weights must occur in a complete OneMinMax archive. -/
theorem oneMinMaxFullFront_extremes {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (h : oneMinMaxFullFront population) :
    0 ∈ representedWeights population ∧
      n ∈ representedWeights population := by
  exact ⟨h 0 (Nat.zero_le n), h n le_rfl⟩

/-- For OneMinMax a genuinely new Hamming weight is added without removing
any previous genotype: no achievable objective vector strictly dominates
another. This sharpens the general archive-update monotonicity lemma. -/
theorem oneMinMaxPopulation_new_weight_eq_insert {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hnew : ECRuntime.oneCount child ∉ representedWeights population) :
    semoSelect oneMinMax population child = insert child population := by
  classical
  have hreject : ¬ ∃ parent ∈ population,
      weakDominates (oneMinMax parent) (oneMinMax child) := by
    rintro ⟨parent, hp, hdom⟩
    apply hnew
    exact Finset.mem_image.mpr
      ⟨parent, hp, (oneMinMax_weakDominates_iff parent child).mp hdom⟩
  simp [semoSelect, hreject, oneMinMax_no_strictDominance]

/-- OneMinMax changes the *set of represented weights* by inserting exactly
one number (which is already present when the candidate is rejected). -/
theorem oneMinMaxPopulation_weights_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    representedWeights (semoSelect oneMinMax population child) =
      insert (ECRuntime.oneCount child) (representedWeights population) := by
  classical
  by_cases hseen : ECRuntime.oneCount child ∈ representedWeights population
  · obtain ⟨parent, hp, hweight⟩ := Finset.mem_image.mp hseen
    have hreject : semoSelect oneMinMax population child = population :=
      oneMinMaxPopulation_rejects_existing_weight population child
        ⟨parent, hp, hweight⟩
    simp [hreject, hseen]
  · rw [oneMinMaxPopulation_new_weight_eq_insert population child hseen]
    simp [representedWeights]

end ECRuntimeMOCO
