import ECRuntimeMOCO.LaumannsThieleZitzler2004
import ECRuntimeMOCO.SEMOUniformKernel

/-!
# M2 proof candidates: LOTZ and exact SEMO semantics

Deterministic boundary/coverage and population-update lemmas, before a
stochastic proof of the first-hit and cubic-completion results of the paper.
-/

namespace ECRuntimeMOCO

/-- Complementing and reversing an all-zero bitstring produces all ones. -/
@[simp] theorem reversedComplement_allZeros (n : Nat) :
    reversedComplement (ECRuntime.allZeros n) = ECRuntime.allOnes n := by
  rfl

/-- Complementing and reversing all ones produces all zeros. -/
@[simp] theorem reversedComplement_allOnes (n : Nat) :
    reversedComplement (ECRuntime.allOnes n) = ECRuntime.allZeros n := by
  rfl

/-- The all-zero bitstring has `n` trailing zeros. -/
@[simp] theorem trailingZeros_allZeros (n : Nat) :
    trailingZeros (ECRuntime.allZeros n) = n := by
  simp [trailingZeros]

/-- The all-one bitstring has no trailing zeros. -/
@[simp] theorem trailingZeros_allOnes (n : Nat) :
    trailingZeros (ECRuntime.allOnes n) = 0 := by
  simp [trailingZeros]

/-- The leftmost extreme point of the LOTZ Pareto front is attainable. -/
@[simp] theorem lotz_allZeros (n : Nat) :
    lotz (ECRuntime.allZeros n) = (0, n) := by
  simp [lotz]

/-- The rightmost extreme point of the LOTZ Pareto front is attainable. -/
@[simp] theorem lotz_allOnes (n : Nat) :
    lotz (ECRuntime.allOnes n) = (n, 0) := by
  simp [lotz]

/-- Full LOTZ coverage implies the presence of both extreme objective vectors. -/
theorem lotzFullFront_extremes {n : Nat}
    {archive : Finset (Nat × Nat)} (h : lotzFullFront (n := n) archive) :
    (0, n) ∈ archive ∧ (n, 0) ∈ archive := by
  constructor
  · simpa using h 0 (Nat.zero_le n)
  · simpa using h n le_rfl

/-- If an existing LOTZ population weakly dominates an offspring, SEMO
keeps the existing population unchanged (including objective ties). -/
theorem lotzPopulation_rejects_dominated {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ∃ parent ∈ population, weakDominates (lotz parent) (lotz child)) :
    semoSelect lotz population child = population := by
  exact semoSelect_rejected lotz population child h

/-- In the absence of a dominating population member, a LOTZ child is retained. -/
theorem lotzPopulation_accepts_undominated {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ¬ ∃ parent ∈ population, weakDominates (lotz parent) (lotz child)) :
    child ∈ semoSelect lotz population child := by
  exact semoSelect_child_mem lotz population child h

end ECRuntimeMOCO
