import ECRuntimeMOCO.LOTZPreParetoNonboundaryComparable

/-!
M2-B4 source-critical single-bit case partition. The verified interior
prefix cases decrease precisely one objective; the genuinely *middle*
positions strictly after the first zero and strictly before the last one
preserve BOTH objectives. These neutral changes cannot grow a singleton
SEMO archive. Only first-zero/last-one boundary cases remain for the
all-positions pre-Pareto singleton invariant and O(n^2) first phase.
-/
namespace ECRuntimeMOCO

/-- A one-bit mutation in the two-objective neutral middle region leaves
the exact LOTZ objective vector unchanged. -/
theorem lotz_oneBit_middle_neutral
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hlate : ECRuntime.leadingOnes parent < i.val)
    (hbefore : trailingZeros parent < i.rev.val) :
    lotz (oneBitOffspring parent i) = lotz parent := by
  apply Prod.ext
  · exact lotz_oneBit_leading_eq_of_after_firstZero parent i hlate
  · exact lotz_oneBit_trailing_eq_of_before_suffix parent i hbefore

/-- The genuine SEMO selection comparison is automatic for any mutation
at a neutral middle coordinate; no surrogate fitness or mutation. -/
theorem lotz_oneBit_middle_comparable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hlate : ECRuntime.leadingOnes parent < i.val)
    (hbefore : trailingZeros parent < i.rev.val) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) ∨
      weakDominates (lotz (oneBitOffspring parent i)) (lotz parent) := by
  left
  rw [lotz_oneBit_middle_neutral parent i hlate hbefore]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩


/-- All genuine one-bit mutations of a pre-Pareto LOTZ parent EXCEPT the
first-zero or last-one boundary coordinates yield objective-comparable
parents and offspring. The remaining exactly two possible boundary
positions are the first unresolved geometric obligation for the source
singleton-invariant and quadratic first phase. -/
theorem lotz_prePareto_nonboundary_all_comparable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hnotLeadingBoundary : i.val ≠ (lotz parent).1)
    (hnotTrailingBoundary : i.rev.val ≠ trailingZeros parent) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) ∨
      weakDominates (lotz (oneBitOffspring parent i)) (lotz parent) := by
  by_cases hl : i.val < (lotz parent).1
  · exact lotz_prePareto_insideEither_comparable parent i hpre (Or.inl hl)
  by_cases ht : i.rev.val < trailingZeros parent
  · exact lotz_prePareto_insideEither_comparable parent i hpre (Or.inr ht)
  have hlater : ECRuntime.leadingOnes parent < i.val := by
    change i.val ≠ ECRuntime.leadingOnes parent at hnotLeadingBoundary
    change ¬i.val < ECRuntime.leadingOnes parent at hl
    omega
  have hbefore : trailingZeros parent < i.rev.val := by omega
  exact lotz_oneBit_middle_comparable parent i hlater hbefore

end ECRuntimeMOCO
