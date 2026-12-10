import ECRuntimeMOCO.LOTZFirstPhaseCardSensitiveMass
import ECRuntimeMOCO.LOTZPolynomialSeededDrift

/-!
# M2 B4 — occupancy versus maximum LeadingOnes before first canonical hit

Pass A. On a LeadingOnes-unique archive every parent has a distinct first
objective in {0,...,L(P)}. Hence |P| ≤ L(P)+1, which is sharper than
the dimension-only n+1 when L(P)<n. This supplies a state-specific
occupancy constraint for analyzing the cumulative progress hazard. It
still does NOT by itself establish the source's O(n^2) first phase;
using only 1/(|P| n) may still give a cubic sum. A mathematically
stronger multi-parent progress argument remains necessary.

Pass B. Reuse the certified LeadingOnes uniqueness and maximum lemmas,
and Mathlib `Finset.card_image_of_injOn` and `Finset.card_le_card`.
-/
namespace ECRuntimeMOCO

/-- The number of distinct surviving first-objective levels is at most
one plus the currently largest level, even before canonical seeding. -/
theorem lotzLeadingUnique_card_le_maxLevel_succ {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : lotzLeadingUnique population) :
    population.card ≤ lotzMaxLeadingLevel population + 1 := by
  classical
  have himage :
      (population.image ECRuntime.leadingOnes).card = population.card :=
    Finset.card_image_of_injOn
      (s := population) (f := fun x : ECRuntime.BitString n => ECRuntime.leadingOnes x)
      hunique
  have hsubset : population.image ECRuntime.leadingOnes ⊆
      Finset.range (lotzMaxLeadingLevel population + 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by
      have hle := lotz_leadingOnes_le_maxLevel population x hx
      omega)
  calc
    population.card = (population.image ECRuntime.leadingOnes).card := himage.symm
    _ ≤ (Finset.range (lotzMaxLeadingLevel population + 1)).card :=
      Finset.card_le_card hsubset
    _ = lotzMaxLeadingLevel population + 1 := Finset.card_range _

end ECRuntimeMOCO
