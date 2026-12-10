import ECRuntimeMOCO.LOTZCanonicalIntervalExpansionHazard
import ECRuntimeMOCO.LOTZCanonicalIntervalCardinalityDynamics

/-!
M2-B5n: growth-event probability in the real SEMO population row.

Pass A: for any reachable canonical interval (including both boundary cases),
certified actual-kernel support implies that an increase in archive size can
only be the corresponding left or right extension. The total mass of *all*
size-increasing next populations is therefore bounded by the sum of those
extension masses. Each available endpoint has mass <= 2/(m*n), giving
4/(m*n) without an independence hypothesis. This is the one-step stochastic
inequality to be integrated against the stopped LOTZ trajectory in the next
critical drift-lower step; no surrogate birth chain is used here.

Pass B: finite-sum monotonicity and finite singleton summation from Mathlib;
certified genuine normalized SEMO interval closure, cardinality, and hazards.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The genuine normalized SEMO row mass of all successor populations
whose cardinality increases by one. This is not merely a proposal mass. -/
noncomputable def lotzActualIntervalGrowthMass (n lo hi : Nat) : Real :=
  ∑ next : Finset (ECRuntime.BitString n),
    if next.card = (canonicalLOTZInterval n lo hi).card + 1 then
      semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next else 0

/-- Uniform growth-event probability bound for the original SEMO transition,
including the left/right boundary cases and all rejected proposals. -/
theorem lotzActualIntervalGrowthMass_le_four_div
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    lotzActualIntervalGrowthMass n lo hi ≤
      4 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
  classical
  let cur := canonicalLOTZInterval n lo hi
  let left := canonicalLOTZInterval n (lo - 1) hi
  let right := canonicalLOTZInterval n lo (hi + 1)
  let P := semoTotalTransition lotz cur
  have hnonneg (next : Finset (ECRuntime.BitString n)) : 0 ≤ P next :=
    (semoTotalTransition_stochastic lotz).1 cur next
  have hpoint (next : Finset (ECRuntime.BitString n)) :
      (if next.card = cur.card + 1 then P next else 0) ≤
        (if 0 < lo ∧ next = left then P next else 0) +
        (if hi < n ∧ next = right then P next else 0) := by
    have hL : 0 ≤ (if 0 < lo ∧ next = left then P next else 0) := by
      split_ifs with h
      · exact hnonneg next
      · exact (le_refl (0 : Real))
    have hR : 0 ≤ (if hi < n ∧ next = right then P next else 0) := by
      split_ifs with h
      · exact hnonneg next
      · exact (le_refl (0 : Real))
    by_cases hmass : P next = 0
    · have hz : (if next.card = cur.card + 1 then P next else 0) = 0 := by
        split_ifs <;> simp [hmass]
      rw [hz]
      exact add_nonneg hL hR
    · rcases canonicalLOTZInterval_actual_positive_successor_closed
          n lo hi hlo hhi hn next hmass with heq | ⟨hleft, heq⟩ | ⟨hright, heq⟩
      · have hno : next.card ≠ cur.card + 1 := by
          dsimp [cur]
          rw [heq]
          omega
        simp only [if_neg hno]
        exact add_nonneg hL hR
      · have hsel : (if 0 < lo ∧ next = left then P next else 0) = P next := by
          exact if_pos ⟨hleft, heq⟩
        rw [hsel]
        calc
          (if next.card = cur.card + 1 then P next else 0) ≤ P next := by
            split_ifs with hh
            · exact le_rfl
            · exact hnonneg next
          _ ≤ P next + (if hi < n ∧ next = right then P next else 0) :=
            le_add_of_nonneg_right hR
      · have hsel : (if hi < n ∧ next = right then P next else 0) = P next := by
          exact if_pos ⟨hright, heq⟩
        rw [hsel]
        calc
          (if next.card = cur.card + 1 then P next else 0) ≤ P next := by
            split_ifs with hh
            · exact le_rfl
            · exact hnonneg next
          _ ≤ (if 0 < lo ∧ next = left then P next else 0) + P next :=
            le_add_of_nonneg_left hL
  have hsum : lotzActualIntervalGrowthMass n lo hi ≤
      (if 0 < lo then P left else 0) + (if hi < n then P right else 0) := by
    unfold lotzActualIntervalGrowthMass
    change (∑ next : Finset (ECRuntime.BitString n),
        if next.card = cur.card + 1 then P next else 0) ≤ _
    calc
      _ ≤ ∑ next : Finset (ECRuntime.BitString n),
          ((if 0 < lo ∧ next = left then P next else 0) +
            (if hi < n ∧ next = right then P next else 0)) :=
        Finset.sum_le_sum (fun next _ => hpoint next)
      _ = (if 0 < lo then P left else 0) +
          (if hi < n then P right else 0) := by
        rw [Finset.sum_add_distrib]
        by_cases hleft : 0 < lo <;> by_cases hright : hi < n <;>
          simp [hleft, hright]
  have hL : (if 0 < lo then P left else 0) ≤
      2 / ((cur.card : Real) * (n : Real)) := by
    by_cases hl : 0 < lo
    · simpa only [if_pos hl] using
        (canonicalLOTZInterval_lower_extension_mass_le_two_div
          n lo hi hl hlo hhi)
    · simp only [if_neg hl]
      positivity
  have hR : (if hi < n then P right else 0) ≤
      2 / ((cur.card : Real) * (n : Real)) := by
    by_cases hr : hi < n
    · simpa only [if_pos hr] using
        (canonicalLOTZInterval_upper_extension_mass_le_two_div
          n lo hi hlo hr)
    · simp only [if_neg hr]
      positivity
  calc
    lotzActualIntervalGrowthMass n lo hi ≤
        (if 0 < lo then P left else 0) + (if hi < n then P right else 0) := hsum
    _ ≤ 2 / ((cur.card : Real) * (n : Real)) +
          2 / ((cur.card : Real) * (n : Real)) := add_le_add hL hR
    _ = 4 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
      dsimp [cur]
      ring

end ECRuntimeMOCO
