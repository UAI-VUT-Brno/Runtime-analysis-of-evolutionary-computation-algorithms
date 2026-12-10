import ECRuntimeMOCO.SEMOUniformKernelNormalization

/-!
# M2/M3: support and invariance of the uniform SEMO transition

An explicit finite row-sum-one theorem was compiler-verified in round 471--475.
Here we show that no positive-probability transition from a nonempty genotype
archive can lead to an empty archive, so later Markov-chain constructions can
restrict the state space without silently conditioning on a zero-mass event.
-/

namespace ECRuntimeMOCO

/-- SEMO preserves nonemptiness for every legal parent/index selection. -/
theorem semoStep_preserves_nonempty {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (choice : SEMOChoice population) :
    (semoStep fitness population choice).Nonempty := by
  exact semoSelect_nonempty fitness population
    (oneBitOffspring choice.parent choice.flip_index) hpop

/-- The uniform SEMO transition gives zero mass to the empty population
when started from a nonempty population. -/
theorem semoTransitionWeight_empty_next {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) :
    semoTransitionWeight fitness population ∅ = 0 := by
  classical
  unfold semoTransitionWeight
  apply Finset.sum_eq_zero
  intro parent hp
  apply Finset.sum_eq_zero
  intro index hi
  have hne : semoSelect fitness population
      (oneBitOffspring parent index) ≠ ∅ := by
    intro heq
    obtain ⟨element, hmem⟩ :=
      semoSelect_nonempty fitness population (oneBitOffspring parent index) hpop
    rw [heq] at hmem
    simp at hmem
  simp [hne]

end ECRuntimeMOCO
