import ECRuntimeMOCO.LaumannsThieleZitzler2004Proofs

/-!
# M2: LOTZ endpoints and genotype-level front coverage

A full Pareto front is expressed in objective space, whereas uniform SEMO
selects *genotypes*. These results establish necessary/sufficient endpoint
representatives without identifying objective vectors with search points.
The interval-closure and cubic-runtime theorems remain open.
-/

namespace ECRuntimeMOCO

/-- The canonical LOTZ front representative: a one-prefix of length `k`,
followed by a zero-suffix. Proving the exact objective equality for all `k`
is a next-stage proof obligation. -/
def canonicalLOTZ (n k : Nat) : ECRuntime.BitString n :=
  fun i => decide (i.val < k)

/-- The first canonical representative is the all-zero string. -/
@[simp] theorem canonicalLOTZ_zero (n : Nat) :
    canonicalLOTZ n 0 = ECRuntime.allZeros n := by
  funext i
  simp [canonicalLOTZ, ECRuntime.allZeros]

/-- The final canonical representative is the all-one string. -/
@[simp] theorem canonicalLOTZ_full (n : Nat) :
    canonicalLOTZ n n = ECRuntime.allOnes n := by
  funext i
  simp [canonicalLOTZ, ECRuntime.allOnes, i.isLt]

/-- Both LOTZ coordinates are bounded by the search dimension. -/
theorem lotz_coordinates_le {n : Nat} (x : ECRuntime.BitString n) :
    (lotz x).1 ≤ n ∧ (lotz x).2 ≤ n := by
  exact ⟨ECRuntime.leadingOnes_le x,
    ECRuntime.leadingOnes_le (reversedComplement x)⟩

/-- The all-one search point witnesses the rightmost LOTZ objective vector. -/
theorem lotzImage_right_endpoint_of_allOnes {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (h : ECRuntime.allOnes n ∈ population) :
    (n, 0) ∈ lotzImage population := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨ECRuntime.allOnes n, h, by simp⟩

/-- The all-zero search point witnesses the leftmost LOTZ objective vector. -/
theorem lotzImage_left_endpoint_of_allZeros {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (h : ECRuntime.allZeros n ∈ population) :
    (0, n) ∈ lotzImage population := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨ECRuntime.allZeros n, h, by simp⟩

/-- Complete LOTZ front coverage forces the actual all-one genotype to be
present (not merely some arbitrary search point with objective value n). -/
theorem lotzFullFront_population_contains_allOnes {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hfull : lotzFullFront (n := n) (lotzImage population)) :
    ECRuntime.allOnes n ∈ population := by
  classical
  have hr : (n, 0) ∈ lotzImage population :=
    (lotzFullFront_extremes hfull).2
  obtain ⟨x, hx, hfit⟩ := Finset.mem_image.mp hr
  have hlo : ECRuntime.leadingOnes x = n := by
    have hf := congrArg Prod.fst hfit
    simpa [lotz] using hf
  have hones : x = ECRuntime.allOnes n :=
    (ECRuntime.leadingOnes_eq_dim_iff x).mp hlo
  simpa [hones] using hx

end ECRuntimeMOCO
