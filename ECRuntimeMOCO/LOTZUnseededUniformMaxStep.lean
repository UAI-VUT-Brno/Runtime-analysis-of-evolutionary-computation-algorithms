import ECRuntimeMOCO.LOTZLeadingOnesMonotoneSelection
import ECRuntimeMOCO.LOTZUnseededMaxProgress
import ECRuntimeMOCO.LOTZUnseededPopulationInvariant

/-!
# M2 / Proof 46: uniform and monotone first-canonical access step

Pass A (mathematics): Suppose n>0 and P is nonempty and LeadingOnes-unique.
The already verified finite argmax lemma produces a legal first-zero mutation
in every P missing the all-ones genotype. The accepted successor has larger
LeadingOnes than every resident and actual transition mass >=1/(|P|n).
The uniqueness invariant gives |P|<=n+1; normalization gives the SAME bound
for the actual completed SEMO Markov matrix, hence a dimension-only lower
bound 1/(n(n+1)). Separately, EVERY nonzero transition preserves the
existence of a resident at least as large in LeadingOnes as any old witness.
These two facts, not an independence hypothesis, are the ingredients for a
subsequent additive-drift theorem for the population maximum.

Pass B (Lean): Reuse Mathlib's finite max-image theorem indirectly through
`lotz_unseeded_maximal_progress_choice`, the certified uniqueness cardinality
bound, `semoTotalTransition_valid_row`, and the actual-selector monotonicity.
No source theorem, original hypothesis or previous proof is modified.
These are compiler-pending bridging lemmas, not a hitting-time theorem.
-/

namespace ECRuntimeMOCO

/-- A genuine positive-weight LOTZ SEMO transition preserves every achieved
lower bound on some resident's LeadingOnes, without canonical seeding. -/
theorem lotz_unseeded_level_persists_under_positive_transition {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hweight : semoTotalTransition lotz population next ≠ 0)
    (level : Nat)
    (hwitness : ∃ old ∈ population, level ≤ ECRuntime.leadingOnes old) :
    ∃ survivor ∈ next, level ≤ ECRuntime.leadingOnes survivor := by
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  rw [← hnext]
  exact lotz_leadingOnes_lower_bound_select population
    (oneBitOffspring parent index) level hwitness

/-- Every unseeded valid LOTZ population missing the all-ones endpoint has
an actual SEMO successor with a strictly larger LeadingOnes maximum and
transition probability at least `1/(n(n+1))`. No interval invariant. -/
theorem lotz_unseeded_uniform_strict_max_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : lotzLeadingUnique population)
    (hnotfinal : ECRuntime.allOnes n ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      (∃ child ∈ next, ∀ old ∈ population,
        ECRuntime.leadingOnes old < ECRuntime.leadingOnes child) ∧
      (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
        semoTotalTransition lotz population next := by
  obtain ⟨next, hstrict, hchoice⟩ :=
    lotz_unseeded_maximal_progress_choice population hpop hnotfinal
  have hcard : population.card ≤ n + 1 :=
    lotzLeadingUnique_card_le population hunique
  have hcardpos : (0 : Real) < (population.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hpop)
  have hnpos : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hnplus : (0 : Real) < ((n + 1 : Nat) : Real) := by
    positivity
  have hcardreal : (population.card : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hcard
  have hfrac :
      (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
        1 / ((population.card : Real) * (n : Real)) := by
    apply (div_le_div_iff₀ (mul_pos hnplus hnpos)
      (mul_pos hcardpos hnpos)).2
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hcardreal hnpos.le)
  refine ⟨next, hstrict, ?_⟩
  rw [semoTotalTransition_valid_row lotz population next hpop hn]
  exact hfrac.trans hchoice

end ECRuntimeMOCO
