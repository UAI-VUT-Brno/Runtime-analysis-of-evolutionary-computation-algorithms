import ECRuntimeMOCO.LOTZOneBitReverseComplement
import ECRuntimeMOCO.LOTZPrefixSuffixDisjoint

/-!
M2-B4, source-faithful first-phase geometry. For a non-Pareto genotype
(the sum of the two LOTZ objectives is strictly less than n), a one-bit
flip *inside* one of the two established objective prefixes cannot change
the opposite objective. The true uniform one-bit mutation and verified
LeadingOnes and trailingZeros case lemmas are used; no assumed population
size or surrogate mutation is introduced. Boundary flips and full
neighbor comparability remain open.
-/
namespace ECRuntimeMOCO

private theorem lotz_flip_reverse_coordinate_sum {n : Nat} (i : Fin n) :
    i.val + i.rev.val + 1 = n := by
  change i.val + (n - (i.val + 1)) + 1 = n
  omega

/-- A flip strictly inside the LeadingOnes prefix is strictly after the
TrailingZeros suffix in reversed coordinates, from pre-Pareto slack. -/
theorem lotz_prePareto_insideLeading_afterTrailing {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.val < (lotz parent).1) :
    trailingZeros parent < i.rev.val := by
  have hrev := lotz_flip_reverse_coordinate_sum i
  change ECRuntime.leadingOnes parent + trailingZeros parent < n at hpre
  change i.val < ECRuntime.leadingOnes parent at hinside
  omega

/-- Inside the parent's LeadingOnes prefix, the real one-bit offspring
preserves the other LOTZ objective before reaching the Pareto front. -/
theorem lotz_prePareto_insideLeading_trailingStable {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.val < (lotz parent).1) :
    (lotz (oneBitOffspring parent i)).2 = (lotz parent).2 := by
  exact lotz_oneBit_trailing_eq_of_before_suffix parent i
    (lotz_prePareto_insideLeading_afterTrailing parent i hpre hinside)

/-- Dually, a flip strictly inside the TrailingZeros suffix is strictly
after the leading prefix in original coordinates. -/
theorem lotz_prePareto_insideTrailing_afterLeading {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.rev.val < trailingZeros parent) :
    ECRuntime.leadingOnes parent < i.val := by
  have hrev := lotz_flip_reverse_coordinate_sum i
  change ECRuntime.leadingOnes parent + trailingZeros parent < n at hpre
  omega

/-- Inside the parent's trailing-zero suffix, the real one-bit offspring
preserves the other LOTZ objective before reaching the Pareto front. -/
theorem lotz_prePareto_insideTrailing_leadingStable {n : Nat}
    (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.rev.val < trailingZeros parent) :
    (lotz (oneBitOffspring parent i)).1 = (lotz parent).1 := by
  exact lotz_oneBit_leading_eq_of_after_firstZero parent i
    (lotz_prePareto_insideTrailing_afterLeading parent i hpre hinside)

end ECRuntimeMOCO
