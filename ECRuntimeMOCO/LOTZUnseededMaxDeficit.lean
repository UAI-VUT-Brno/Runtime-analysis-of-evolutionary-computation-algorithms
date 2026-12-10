import ECRuntimeMOCO.LOTZUnseededUniformMaxStep
import Mathlib.Data.Finset.Max

/-!
# M2 / Proof 47: monotone bounded maximal-LeadingOnes potential

## Pass A: mathematics
For a nonempty population P, let L(P)=max{LeadingOnes(x):x in P}.
Since every genotype has at most n leading one-bits, 0 <= L(P) <= n.
Every positive-mass actual LOTZ SEMO step preserves a survivor with
LeadingOnes at least L(P), hence L is pathwise nondecreasing. If L(P)<n,
the certified unseeded progress theorem selects an actual successor P' with
L(P')>L(P) and probability at least 1/(n(n+1)), assuming LeadingOnes
uniqueness. Thus the integer deficit D(P)=n-L(P) is bounded, cannot grow
on a positive-mass transition, and admits a uniformly positive strictly
decreasing step before reaching the canonical all-ones endpoint.

This candidate targets the *algorithm-specific potential and progress*.
It deliberately does not assert a hitting-time bound without a verified
full-kernel drift argument. The next critical theorem should use
`ECRuntime.additiveDrift_runtimeSup_le` with a guarded potential and the
established closed LeadingOnes-unique invariant.

## Pass B: Lean interfaces
Use Mathlib's `Finset.le_sup`, `Finset.sup_le`, `Finset.exists_max_image`
and the already HPC-certified `lotz_unseeded_*` transitions. Do not
introduce extra source-paper assumptions, opaque proof placeholders, or
new axioms. This is a compiler-pending, paper-local candidate.
-/

namespace ECRuntimeMOCO

/-- Largest represented LOTZ LeadingOnes value, with zero for the empty set. -/
noncomputable def lotzMaxLeadingLevel {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Nat :=
  population.sup ECRuntime.leadingOnes

/-- The maximum population level never exceeds the bit-string dimension. -/
theorem lotz_maxLeadingLevel_le_dim {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    lotzMaxLeadingLevel population ≤ n := by
  unfold lotzMaxLeadingLevel
  apply Finset.sup_le
  intro x _hx
  exact ECRuntime.leadingOnes_le x

/-- Every resident's LeadingOnes value is below the population maximum. -/
theorem lotz_leadingOnes_le_maxLevel {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (x : ECRuntime.BitString n) (hx : x ∈ population) :
    ECRuntime.leadingOnes x ≤ lotzMaxLeadingLevel population := by
  exact Finset.le_sup hx

/-- Actual positive-probability SEMO transitions never decrease the maximum. -/
theorem lotz_maxLeadingLevel_mono_of_positive_transition {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzMaxLeadingLevel population ≤ lotzMaxLeadingLevel next := by
  unfold lotzMaxLeadingLevel
  apply Finset.sup_le
  intro old hold
  obtain ⟨survivor, hsurvivor, hle⟩ :=
    lotz_unseeded_level_persists_under_positive_transition
      population next hn hpop hweight
      (ECRuntime.leadingOnes old) ⟨old, hold, le_refl _⟩
  exact hle.trans (Finset.le_sup hsurvivor)

/-- Terminal maximum `n` is equivalent to containing the first canonical
LOTZ endpoint, for a nonempty population. -/
theorem lotz_maxLeadingLevel_eq_dim_iff {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) :
    lotzMaxLeadingLevel population = n ↔
      ECRuntime.allOnes n ∈ population := by
  classical
  obtain ⟨maximizer, hmem, hmax⟩ :=
    Finset.exists_max_image population ECRuntime.leadingOnes hpop
  have hmaxeq : lotzMaxLeadingLevel population =
      ECRuntime.leadingOnes maximizer := by
    apply le_antisymm
    · apply Finset.sup_le
      intro old hold
      exact hmax old hold
    · exact Finset.le_sup hmem
  constructor
  · intro hlevel
    have heq : maximizer = ECRuntime.allOnes n :=
      (ECRuntime.leadingOnes_eq_dim_iff maximizer).mp
        (hmaxeq.symm.trans hlevel)
    exact heq ▸ hmem
  · intro hfinal
    apply le_antisymm (lotz_maxLeadingLevel_le_dim population)
    have heq : ECRuntime.leadingOnes (ECRuntime.allOnes n) = n :=
      (ECRuntime.leadingOnes_eq_dim_iff _).mpr rfl
    have hle := lotz_leadingOnes_le_maxLevel population
      (ECRuntime.allOnes n) hfinal
    rw [heq] at hle
    exact hle

/-- The exact nonnegative integer deficit for the first canonical endpoint. -/
noncomputable def lotzFirstCanonicalDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Nat :=
  n - lotzMaxLeadingLevel population

/-- Positive-mass actual transitions cannot increase the first-endpoint deficit. -/
theorem lotz_firstCanonicalDeficit_mono_of_positive_transition {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzFirstCanonicalDeficit next ≤ lotzFirstCanonicalDeficit population := by
  unfold lotzFirstCanonicalDeficit
  have hmono := lotz_maxLeadingLevel_mono_of_positive_transition
    population next hn hpop hweight
  omega

/-- There is a strictly deficit-decreasing actual SEMO step with a
uniform, polynomial probability bound, without prior canonical seeding. -/
theorem lotz_firstCanonicalDeficit_uniform_strict_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hunique : lotzLeadingUnique population)
    (hnotfinal : ECRuntime.allOnes n ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      lotzFirstCanonicalDeficit next < lotzFirstCanonicalDeficit population ∧
      (1 / (((n + 1 : Nat) : Real) * (n : Real)) : Real) ≤
        semoTotalTransition lotz population next := by
  classical
  obtain ⟨next, ⟨child, hchild, hstrict⟩, hmass⟩ :=
    lotz_unseeded_uniform_strict_max_step population hn hpop hunique hnotfinal
  obtain ⟨maximizer, hmem, hmax⟩ :=
    Finset.exists_max_image population ECRuntime.leadingOnes hpop
  have hmaxeq : lotzMaxLeadingLevel population =
      ECRuntime.leadingOnes maximizer := by
    apply le_antisymm
    · apply Finset.sup_le
      intro old hold
      exact hmax old hold
    · exact Finset.le_sup hmem
  have hstrictmax : lotzMaxLeadingLevel population <
      lotzMaxLeadingLevel next := by
    calc
      lotzMaxLeadingLevel population = ECRuntime.leadingOnes maximizer := hmaxeq
      _ < ECRuntime.leadingOnes child := hstrict maximizer hmem
      _ ≤ lotzMaxLeadingLevel next := Finset.le_sup hchild
  have hbelow : lotzMaxLeadingLevel population < n := by
    have hle := lotz_maxLeadingLevel_le_dim population
    have hneq : lotzMaxLeadingLevel population ≠ n := by
      intro heq
      exact hnotfinal ((lotz_maxLeadingLevel_eq_dim_iff population hpop).mp heq)
    omega
  refine ⟨next, ?_, hmass⟩
  unfold lotzFirstCanonicalDeficit
  have hnextle := lotz_maxLeadingLevel_le_dim next
  omega

end ECRuntimeMOCO
