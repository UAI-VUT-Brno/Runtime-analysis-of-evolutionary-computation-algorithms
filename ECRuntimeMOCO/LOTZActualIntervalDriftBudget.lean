import ECRuntimeMOCO.LOTZActualGrowthEventMass

/-!
M2-B5o: direct conditional one-step potential budget in the ORIGINAL SEMO row.

Pass A. On any canonical interval of cardinality m, source SEMO has only
self-loops or a cardinality increment by one. The lower-bound potential
V(m)=n/8 *(n(n+1)-(m-1)m) decreases by exactly nm/4 on an increment.
The genuine probability of increment is <=4/(nm), so the expected potential
DECREASE in one SEMO step is <=1. This is a row-level source theorem, not
a stopped-process drift theorem; stopping/hitting-time transfer stays OPEN.
Unlike surrogate geometric holding times, every normalized genotype successor
(including rejected proposals) is summed in the actual source row.

Pass B. Reuse certified actual-cardinality skip-free and the independent
Proof119 (currently undergoing repaired HPC verification) actual growth-mass
bound, finite sum congruence and elementary real-field normalization.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Algebraic copy of the guarded LOTZ missing-front potential in real
cardinality coordinates. On the reachable range `1 <= m <= n+1` it agrees
with `(n/4) * ∑ j ∈ Icc m n, j`. -/
noncomputable def lotzSourceLowerPotential (n m : Nat) : Real :=
  (n : Real) / 8 *
    ((n : Real) * ((n : Real) + 1) -
      ((m : Real) - 1) * (m : Real))

/-- Exactly one accepted new Pareto point removes `n*m/4` budget units. -/
theorem lotzSourceLowerPotential_drop (n m : Nat) :
    lotzSourceLowerPotential n m - lotzSourceLowerPotential n (m + 1) =
      (n : Real) * (m : Real) / 4 := by
  unfold lotzSourceLowerPotential
  push_cast
  ring

/-- Actual one-step expected budget reduction is at most one. The expectation
uses the *original genotype-level normalized SEMO transition matrix*, not
a birth-chain approximation. Source-paper hitting-time transfer is open. -/
theorem lotzActualInterval_expected_potential_drop_le_one
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n) :
    (∑ next : Finset (ECRuntime.BitString n),
      (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card -
        lotzSourceLowerPotential n next.card) *
        semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next) ≤ 1 := by
  classical
  let cur := canonicalLOTZInterval n lo hi
  let m := cur.card
  let P := semoTotalTransition lotz cur
  have hcardpos : 0 < m := by
    dsimp [m, cur]
    apply Finset.card_pos.mpr
    exact ⟨canonicalLOTZ n hi,
      canonicalLOTZInterval_upper_mem n lo hi hlo⟩
  have hmReal : (m : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcardpos)
  have hnReal : (n : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hterm (next : Finset (ECRuntime.BitString n)) :
      (lotzSourceLowerPotential n m - lotzSourceLowerPotential n next.card) * P next =
        ((n : Real) * (m : Real) / 4) *
          (if next.card = m + 1 then P next else 0) := by
    by_cases hz : P next = 0
    · simp [hz]
    · have hs : next.card = m ∨ next.card = m + 1 := by
        exact canonicalLOTZInterval_actual_positive_successor_card
          n lo hi hlo hhi hn next hz
      rcases hs with hsame | hnext
      · rw [hsame]
        simp
      · rw [hnext]
        rw [lotzSourceLowerPotential_drop]
        simp
  have hsum :
      (∑ next : Finset (ECRuntime.BitString n),
        (lotzSourceLowerPotential n m - lotzSourceLowerPotential n next.card) *
          P next) =
        ((n : Real) * (m : Real) / 4) *
          lotzActualIntervalGrowthMass n lo hi := by
    unfold lotzActualIntervalGrowthMass
    change (∑ next : Finset (ECRuntime.BitString n),
        (lotzSourceLowerPotential n m - lotzSourceLowerPotential n next.card) *
          P next) = ((n : Real) * (m : Real) / 4) *
            (∑ next : Finset (ECRuntime.BitString n),
              if next.card = m + 1 then P next else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro next _
    exact hterm next
  have hbound : lotzActualIntervalGrowthMass n lo hi ≤
      4 / ((m : Real) * (n : Real)) :=
    lotzActualIntervalGrowthMass_le_four_div n lo hi hlo hhi hn
  calc
    (∑ next : Finset (ECRuntime.BitString n),
        (lotzSourceLowerPotential n (canonicalLOTZInterval n lo hi).card -
          lotzSourceLowerPotential n next.card) *
          semoTotalTransition lotz (canonicalLOTZInterval n lo hi) next) =
      ((n : Real) * (m : Real) / 4) *
        lotzActualIntervalGrowthMass n lo hi := hsum
    _ ≤ ((n : Real) * (m : Real) / 4) *
          (4 / ((m : Real) * (n : Real))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1 := by
      field_simp [hmReal, hnReal]

end ECRuntimeMOCO
