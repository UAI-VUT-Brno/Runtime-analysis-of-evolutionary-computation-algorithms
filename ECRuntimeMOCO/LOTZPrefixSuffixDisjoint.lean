import ECRuntimeMOCO.LOTZOneBitPrefixCase

/-!
M2-B4: a direct bit-level incompatibility needed for the all-positions
comparability argument on the true LOTZ genotype space. A bit within the
LeadingOnes prefix is true, whereas the same bit within the TrailingZeros
suffix is false. This is independent of the pending reverse-complement
mutation conjugacy and can be checked separately.
-/
namespace ECRuntimeMOCO

/-- A genotype coordinate cannot belong simultaneously to the leading-one
prefix and the trailing-zero suffix. This eliminates the only simultaneous
strict-truncation case in the two-objective one-bit comparison. -/
theorem lotz_prefix_suffix_not_both_strict {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n) :
    ¬ (i.val < ECRuntime.leadingOnes parent ∧
        i.rev.val < trailingZeros parent) := by
  rintro ⟨hprefix, hsuffix⟩
  have htrue := ECRuntime.bit_eq_true_of_lt_leadingOnes parent i hprefix
  have hrevtrue := ECRuntime.bit_eq_true_of_lt_leadingOnes
    (reversedComplement parent) i.rev hsuffix
  have hrevfalse : (reversedComplement parent) i.rev = false := by
    simp [reversedComplement, htrue]
  rw [hrevfalse] at hrevtrue
  cases hrevtrue

end ECRuntimeMOCO
