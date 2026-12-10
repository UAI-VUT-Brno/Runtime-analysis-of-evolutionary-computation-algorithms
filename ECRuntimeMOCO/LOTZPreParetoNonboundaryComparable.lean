import ECRuntimeMOCO.LOTZPreParetoCrossObjectiveStable

/-!
M2 B4: actual SEMO one-bit offspring comparisons in the two difficult
interior-prefix regions, before any Pareto point. These are genuine
weak-dominance relations and can be used directly with the *certified*
singleton-selection theorem. Boundary flips are still a separate obligation.
-/
namespace ECRuntimeMOCO

/-- Flipping inside the LeadingOnes prefix decreases that objective and
preserves TrailingZeros for any non-Pareto parent. -/
theorem lotz_prePareto_insideLeading_weakDominates
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.val < (lotz parent).1) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) := by
  unfold weakDominates
  constructor
  · rw [lotz_oneBit_leading_eq_of_inside_prefix parent i hinside]
    exact Nat.le_of_lt hinside
  · rw [lotz_prePareto_insideLeading_trailingStable parent i hpre hinside]

/-- Flipping inside the TrailingZeros suffix decreases that objective
and preserves LeadingOnes for a non-Pareto parent. -/
theorem lotz_prePareto_insideTrailing_weakDominates
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.rev.val < trailingZeros parent) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) := by
  unfold weakDominates
  constructor
  · rw [lotz_prePareto_insideTrailing_leadingStable parent i hpre hinside]
  · rw [lotz_oneBit_trailing_eq_of_inside_suffix parent i hinside]
    exact Nat.le_of_lt hinside

/-- In either established objective prefix, an actual one-bit SEMO
mutation cannot create an incomparable archive entry. -/
theorem lotz_prePareto_insideEither_comparable
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hinside : i.val < (lotz parent).1 ∨
      i.rev.val < trailingZeros parent) :
    weakDominates (lotz parent) (lotz (oneBitOffspring parent i)) ∨
      weakDominates (lotz (oneBitOffspring parent i)) (lotz parent) := by
  left
  rcases hinside with h | h
  · exact lotz_prePareto_insideLeading_weakDominates parent i hpre h
  · exact lotz_prePareto_insideTrailing_weakDominates parent i hpre h

end ECRuntimeMOCO
