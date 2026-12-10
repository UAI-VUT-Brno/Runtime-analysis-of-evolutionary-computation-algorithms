import ECRuntimeMOCO.LOTZPreParetoSingletonSelect
import ECRuntimeMOCO.LOTZCanonicalMutationAccess
import ECRuntime.LeadingOnesSymmetry

/-!
M2-B4, pass A: the first-order objective changes under the exact one-bit
SEMO variation. Beyond the first zero, LeadingOnes is unchanged; flipping
any bit before it fixes the new value at the flipped coordinate. These two
cases are used with the *mirrored trailing-zero* facts in the unresolved
pre-Pareto objective comparability proof. Source SEMO mutation, no proxy.

Pass B: reuse ECRuntime.leadingOnes_coordinateFlip_eq_of_lt and
leadingOnes_coordinateFlip_eq_of_gt, and the previously checked exact
oneBitOffspring/coordinateFlip conjugacy.
-/
namespace ECRuntimeMOCO

/-- Flipping a bit strictly after the first zero cannot change LOTZ's
LeadingOnes objective. -/
theorem lotz_oneBit_leading_eq_of_after_firstZero {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hlate : ECRuntime.leadingOnes parent < i.val) :
    (lotz (oneBitOffspring parent i)).1 = (lotz parent).1 := by
  simp only [lotz]
  rw [lotz_oneBitOffspring_eq_coordinateFlip]
  exact ECRuntime.leadingOnes_coordinateFlip_eq_of_lt parent i hlate

/-- Flipping an actual one-bit inside the leading prefix truncates the
LeadingOnes objective exactly at that coordinate. -/
theorem lotz_oneBit_leading_eq_of_inside_prefix {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hinside : i.val < ECRuntime.leadingOnes parent) :
    (lotz (oneBitOffspring parent i)).1 = i.val := by
  simp only [lotz]
  rw [lotz_oneBitOffspring_eq_coordinateFlip]
  exact ECRuntime.leadingOnes_coordinateFlip_eq_of_gt parent i hinside

end ECRuntimeMOCO
