import ECRuntimeMOCO.LOTZPreParetoMiddleComparable

/-! M2-B4: the source SEMO first-phase critical obligation. The only
missing mutation cases after the audited nonboundary theorem are flips
at the first zero and at the last one. The first zero and last one cannot
coincide on a non-Pareto genotype; otherwise the same bit would be both
zero and one. This theorem proves their exact other-objective stability
under the genuine one-bit offspring and combines the cases into full
pre-Pareto weak comparability. No assumed archive size. -/
namespace ECRuntimeMOCO

private theorem lotz_boundary_index_sum {n : Nat} (i : Fin n) :
    i.val + i.rev.val + 1 = n := by
  change i.val + (n - (i.val + 1)) + 1 = n
  omega

/-- Flipping precisely the first zero cannot change the TrailingZeros
objective on a non-Pareto LOTZ search point. -/
theorem lotz_prePareto_firstZero_trailingStable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hfirst : i.val = (lotz parent).1) :
    (lotz (oneBitOffspring parent i)).2 = (lotz parent).2 := by
  have hrev := lotz_boundary_index_sum i
  have hpre' : ECRuntime.leadingOnes parent + trailingZeros parent < n := hpre
  have hfirst' : i.val = ECRuntime.leadingOnes parent := hfirst
  have hle : trailingZeros parent ≤ i.rev.val := by omega
  have hneq : trailingZeros parent ≠ i.rev.val := by
    intro heq
    have hbit : parent i = false :=
      ECRuntime.bit_eq_false_of_leadingOnes_eq parent i hfirst'.symm
    have hrevbit : (reversedComplement parent) i.rev = false :=
      ECRuntime.bit_eq_false_of_leadingOnes_eq (reversedComplement parent)
        i.rev heq
    simp [reversedComplement, hbit] at hrevbit
  exact lotz_oneBit_trailing_eq_of_before_suffix parent i (lt_of_le_of_ne hle hneq)

/-- Flipping precisely the last one cannot change LeadingOnes before the
Pareto front. This is the reverse-complement mirror of the first-zero case. -/
theorem lotz_prePareto_lastOne_leadingStable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hlast : i.rev.val = trailingZeros parent) :
    (lotz (oneBitOffspring parent i)).1 = (lotz parent).1 := by
  have hrev := lotz_boundary_index_sum i
  have hpre' : ECRuntime.leadingOnes parent + trailingZeros parent < n := hpre
  have hle : ECRuntime.leadingOnes parent ≤ i.val := by omega
  have hneq : ECRuntime.leadingOnes parent ≠ i.val := by
    intro heq
    have hbit : parent i = false :=
      ECRuntime.bit_eq_false_of_leadingOnes_eq parent i heq
    have hrevbit : (reversedComplement parent) i.rev = false :=
      ECRuntime.bit_eq_false_of_leadingOnes_eq (reversedComplement parent)
        i.rev hlast.symm
    simp [reversedComplement, hbit] at hrevbit
  exact lotz_oneBit_leading_eq_of_after_firstZero parent i (lt_of_le_of_ne hle hneq)

/-- Every genuine one-bit offspring of a non-Pareto LOTZ genotype has an
objective vector comparable with its parent. This is the last geometric
step needed by the certified singleton-selection theorem. -/
theorem lotz_prePareto_all_oneBit_comparable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) ∨
      weakDominates (lotz (oneBitOffspring parent i)) (lotz parent) := by
  by_cases hfirst : i.val = (lotz parent).1
  · right
    unfold weakDominates
    constructor
    · rw [lotz_oneBitOffspring_eq_coordinateFlip]
      have hfirst' : ECRuntime.leadingOnes parent = i.val := hfirst.symm
      have himprove := ECRuntime.leadingOnes_coordinateFlip_gt_of_eq parent i hfirst'
      change ECRuntime.leadingOnes parent ≤
        ECRuntime.leadingOnes (ECRuntime.leadingOnesCoordinateFlip i parent)
      calc
        ECRuntime.leadingOnes parent = i.val := hfirst'
        _ ≤ ECRuntime.leadingOnes (ECRuntime.leadingOnesCoordinateFlip i parent) :=
          Nat.le_of_lt himprove
    · rw [lotz_prePareto_firstZero_trailingStable parent i hpre hfirst]
  by_cases hlast : i.rev.val = trailingZeros parent
  · right
    unfold weakDominates
    constructor
    · rw [lotz_prePareto_lastOne_leadingStable parent i hpre hlast]
    · have himprove := ECRuntime.leadingOnes_coordinateFlip_gt_of_eq
          (reversedComplement parent) i.rev hlast.symm
      change trailingZeros parent ≤ trailingZeros (oneBitOffspring parent i)
      rw [show trailingZeros (oneBitOffspring parent i) =
          ECRuntime.leadingOnes (oneBitOffspring (reversedComplement parent) i.rev)
          by rw [← reversedComplement_oneBitOffspring]; rfl]
      rw [lotz_oneBitOffspring_eq_coordinateFlip]
      rw [← hlast]
      exact Nat.le_of_lt himprove
  exact lotz_prePareto_nonboundary_all_comparable parent i hpre hfirst hlast

end ECRuntimeMOCO
