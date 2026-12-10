import ECRuntimeMOCO.LOTZSeededUniformDrift
import ECRuntimeMOCO.LOTZCanonicalLeading

/-!
# M2 / Stage 612: polynomial drift with a leading-ones uniqueness invariant

The dimension-only bound in Stage 607 used the full 2^n bitstring space.
The correct polynomial denominator follows whenever every population member
has a distinct LeadingOnes value. Proving that this or a weaker Pareto
antichain invariant persists for *all reachable* actual SEMO states is a
separate, explicitly outstanding mathematical obligation.
-/

namespace ECRuntimeMOCO

/-- The first LOTZ objective is injective on a population if distinct
stored genotypes have distinct numbers of LeadingOnes. -/
def lotzLeadingUnique {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  Set.InjOn (fun x : ECRuntime.BitString n => ECRuntime.leadingOnes x)
    (↑population : Set (ECRuntime.BitString n))

/-- Pigeonhole bound: a population with one representative per LeadingOnes
level contains at most n+1 parents. -/
theorem lotzLeadingUnique_card_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : lotzLeadingUnique population) :
    population.card ≤ n + 1 := by
  classical
  have himage :
      (population.image ECRuntime.leadingOnes).card = population.card :=
    Finset.card_image_of_injOn
      (s := population)
      (f := fun x : ECRuntime.BitString n => ECRuntime.leadingOnes x)
      hunique
  have hsubset : population.image ECRuntime.leadingOnes ⊆
      Finset.range (n + 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by
      have hb := ECRuntime.leadingOnes_le x
      omega)
  calc
    population.card = (population.image ECRuntime.leadingOnes).card :=
      himage.symm
    _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card hsubset
    _ = n + 1 := Finset.card_range _


/-- LOTZ SEMO preserves LeadingOnes uniqueness under genuine environmental
selection. A child with an occupied first-objective value is either rejected
or strictly dominates, and hence removes, the incumbent at that value.
This is a nontrivial invariant of the source-faithful genotype update. -/
theorem lotzLeadingUnique_select {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hunique : lotzLeadingUnique population) :
    lotzLeadingUnique (semoSelect lotz population child) := by
  classical
  by_cases hreject : ∃ parent ∈ population,
      weakDominates (lotz parent) (lotz child)
  · simpa [semoSelect, hreject] using hunique
  · have hconflict (z : ECRuntime.BitString n)
        (hz : z ∈ population)
        (hzkeep : ¬ strictDominates (lotz child) (lotz z))
        (hfirst : ECRuntime.leadingOnes child = ECRuntime.leadingOnes z) :
        False := by
      have hnotDom : ¬ weakDominates (lotz z) (lotz child) := by
        intro hdom
        exact hreject ⟨z, hz, hdom⟩
      have htail : (lotz z).2 < (lotz child).2 := by
        by_contra hnot
        apply hnotDom
        constructor
        · change ECRuntime.leadingOnes child ≤ ECRuntime.leadingOnes z
          omega
        · omega
      apply hzkeep
      constructor
      · constructor
        · change ECRuntime.leadingOnes z ≤ ECRuntime.leadingOnes child
          omega
        · omega
      · intro heqObj
        have hsnd := congrArg Prod.snd heqObj
        omega
    intro x hx y hy heq
    have hx_cases : x = child ∨
        (x ∈ population ∧ ¬ strictDominates (lotz child) (lotz x)) := by
      simpa [semoSelect, hreject] using hx
    have hy_cases : y = child ∨
        (y ∈ population ∧ ¬ strictDominates (lotz child) (lotz y)) := by
      simpa [semoSelect, hreject] using hy
    rcases hx_cases with rfl | ⟨hxmem, hxkeep⟩
    · rcases hy_cases with rfl | ⟨hymem, hykeep⟩
      · rfl
      · exact False.elim (hconflict y hymem hykeep heq)
    · rcases hy_cases with rfl | ⟨hymem, hykeep⟩
      · exact False.elim (hconflict x hxmem hxkeep heq.symm)
      · exact hunique hxmem hymem heq

/-- A polynomial lower bound for the genuine current-state LOTZ SEMO drift,
without any canonical-interval closure hypothesis. The first-canonical-point
seed and population uniqueness assumptions are kept explicit. -/
theorem lotzMissingCanonicalReal_drift_ge_polynomial {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hunique : lotzLeadingUnique population)
    (hseed : ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := by
  have hcard : population.card ≤ n + 1 :=
    lotzLeadingUnique_card_le population hunique
  have hpop : population.Nonempty := by
    obtain ⟨k, _hk, hk⟩ := hseed
    exact ⟨canonicalLOTZ n k, hk⟩
  have hcardpos : 0 < population.card := Finset.card_pos.mpr hpop
  have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hsmall : (0 : Real) < (population.card : Real) * (n : Real) := by
    have h : (0 : Real) < (population.card : Real) := by exact_mod_cast hcardpos
    positivity
  have hlarge : (0 : Real) < ((n + 1 : Nat) : Real) * (n : Real) := by
    positivity
  have hcardreal : (population.card : Real) ≤ ((n + 1 : Nat) : Real) := by
    exact_mod_cast hcard
  have hmul : (population.card : Real) * (n : Real) ≤
      ((n + 1 : Nat) : Real) * (n : Real) :=
    mul_le_mul_of_nonneg_right hcardreal hnreal.le
  have hfloor :
      1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
        1 / ((population.card : Real) * (n : Real)) := by
    apply (div_le_div_iff₀ hlarge hsmall).2
    simpa only [one_mul] using hmul
  exact hfloor.trans
    (lotzMissingCanonicalReal_drift_ge_seeded
      population hn hseed hmissing)

end ECRuntimeMOCO
