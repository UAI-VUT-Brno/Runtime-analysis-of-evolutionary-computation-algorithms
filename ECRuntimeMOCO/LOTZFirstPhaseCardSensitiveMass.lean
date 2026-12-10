import ECRuntimeMOCO.LOTZUnseededMaxDeficit
import ECRuntimeMOCO.LOTZUnseededMaxProgress

/-!
# M2 B4: archive-size-sensitive actual SEMO first-phase progress

Pass A: The certified maximal-LeadingOnes first-zero mutation is accepted
and has mass 1/(|population| n), BEFORE the previous uniform cardinality
relaxation to 1/(n(n+1)). Sum over *all* genuine next populations with
strictly increasing max LeadingOnes, showing that event mass is bounded
below by this sharper state-dependent probability. This is required to
investigate cumulative archive occupancy for the published O(n^2) first
phase. It does NOT itself imply that sharp expectation bound.

Pass B: Reuse certified `lotz_unseeded_maximal_progress_choice`, actual
SEMO row normalization and Mathlib's `Finset.single_le_sum`.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Genuine normalized SEMO mass of a strictly increasing maximal
LeadingOnes level (not a selected favorable mutation event). -/
noncomputable def lotzFirstPhaseStrictMaxMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if lotzMaxLeadingLevel population < lotzMaxLeadingLevel next
    then semoTotalTransition lotz population next else 0

/-- Exact archive-size-sensitive progress mass; no LeadingOnes-unique
hypothesis, artificial one-step support, or independence assumption. -/
theorem lotz_firstPhase_strictMaxMass_ge_card_sensitive {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hpop : population.Nonempty)
    (hnotfinal : ECRuntime.allOnes n ∉ population) :
    (1 / ((population.card : Real) * (n : Real)) : Real) ≤
      lotzFirstPhaseStrictMaxMass population := by
  classical
  obtain ⟨next, ⟨child, hchild, hstrict⟩, hmass⟩ :=
    lotz_unseeded_maximal_progress_choice population hpop hnotfinal
  obtain ⟨maximizer, hmem, hmax⟩ :=
    Finset.exists_max_image population ECRuntime.leadingOnes hpop
  have hmaxeq : lotzMaxLeadingLevel population =
      ECRuntime.leadingOnes maximizer := by
    apply le_antisymm
    · apply Finset.sup_le
      intro old hold
      exact hmax old hold
    · exact Finset.le_sup hmem
  have hstrictnext : lotzMaxLeadingLevel population <
      lotzMaxLeadingLevel next := by
    calc
      lotzMaxLeadingLevel population = ECRuntime.leadingOnes maximizer := hmaxeq
      _ < ECRuntime.leadingOnes child := hstrict maximizer hmem
      _ ≤ lotzMaxLeadingLevel next := Finset.le_sup hchild
  have hweight : (1 / ((population.card : Real) * (n : Real)) : Real) ≤
      semoTotalTransition lotz population next := by
    rw [semoTotalTransition_valid_row lotz population next hpop hn]
    exact hmass
  have hsum : semoTotalTransition lotz population next ≤
      lotzFirstPhaseStrictMaxMass population := by
    unfold lotzFirstPhaseStrictMaxMass
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun next : Finset (ECRuntime.BitString n) =>
        if lotzMaxLeadingLevel population < lotzMaxLeadingLevel next
        then semoTotalTransition lotz population next else 0)
      (fun other _ => by
        split_ifs
        · exact (semoTotalTransition_stochastic lotz).1 population other
        · exact le_refl 0)
      (Finset.mem_univ next)
    simpa only [if_pos hstrictnext] using hsingle
  exact hweight.trans hsum

end ECRuntimeMOCO
