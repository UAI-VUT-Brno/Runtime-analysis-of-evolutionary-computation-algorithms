import ECRuntimeMOCO.LOTZOneBitPrefixCase

/-!
M2-B4, two-pass critical dependency: reverse-complement conjugacy for the
ACTUAL uniform one-bit SEMO genotype mutation. Since LOTZ's second
objective is LeadingOnes of the reversed complement, this transports the
certified first-objective flip cases to TrailingZeros. It is required for
the all-positions pre-Pareto comparability proof; neither the singleton
invariant nor the O(n²) runtime is claimed here.
-/
namespace ECRuntimeMOCO

/-- Reversing and complementing a true one-bit offspring is the one-bit
offspring at the reversed coordinate of the reversed complement. -/
theorem reversedComplement_oneBitOffspring {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n) :
    reversedComplement (oneBitOffspring parent i) =
      oneBitOffspring (reversedComplement parent) i.rev := by
  funext j
  by_cases hj : j = i.rev
  · subst j
    simp [reversedComplement, oneBitOffspring, ECRuntime.mutateWithMask];
      cases hbit : parent i <;> rfl
  · have hji : j.rev ≠ i := by
      intro heq
      apply hj
      have hrev := congrArg Fin.rev heq
      simpa using hrev
    simp [reversedComplement, oneBitOffspring, ECRuntime.mutateWithMask, hj, hji]

/-- A mutation outside the trailing-zero suffix leaves the second LOTZ
objective unchanged, using the original genotype mutation. -/
theorem lotz_oneBit_trailing_eq_of_before_suffix {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hbefore : trailingZeros parent < i.rev.val) :
    (lotz (oneBitOffspring parent i)).2 = (lotz parent).2 := by
  change ECRuntime.leadingOnes (reversedComplement (oneBitOffspring parent i)) =
    ECRuntime.leadingOnes (reversedComplement parent)
  rw [reversedComplement_oneBitOffspring]
  rw [lotz_oneBitOffspring_eq_coordinateFlip]
  exact ECRuntime.leadingOnes_coordinateFlip_eq_of_lt
    (reversedComplement parent) i.rev hbefore

/-- A mutation strictly within the trailing-zero suffix truncates that
suffix to the reversed mutation coordinate. -/
theorem lotz_oneBit_trailing_eq_of_inside_suffix {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hinside : i.rev.val < trailingZeros parent) :
    (lotz (oneBitOffspring parent i)).2 = i.rev.val := by
  change ECRuntime.leadingOnes (reversedComplement (oneBitOffspring parent i)) =
    i.rev.val
  rw [reversedComplement_oneBitOffspring]
  rw [lotz_oneBitOffspring_eq_coordinateFlip]
  exact ECRuntime.leadingOnes_coordinateFlip_eq_of_gt
    (reversedComplement parent) i.rev hinside

end ECRuntimeMOCO
