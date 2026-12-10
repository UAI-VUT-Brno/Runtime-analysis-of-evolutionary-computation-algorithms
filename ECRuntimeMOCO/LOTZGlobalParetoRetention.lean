import ECRuntimeMOCO.LOTZUniformDeficitProgress
import ECRuntimeMOCO.LOTZCanonicalReverse

/-!
# M2 / Laumanns--Thiele--Zitzler, Stage 572: Pareto retention without interval closure

An arbitrary one-bit SEMO move may create noncanonical points, so the
canonical-interval family should not be assumed closed under every move.
Instead, prove that each genuinely Pareto-optimal canonical LOTZ genotype
is never discarded by *any* SEMO selection step, even if the remaining
population is noncanonical.  This supplies a true-state-space invariant
usable in a full-runtime argument.
-/

namespace ECRuntimeMOCO

/-- The total number of leading ones and trailing zeros never exceeds
`n`.  Otherwise a position would be simultaneously in the leading
one-prefix and the trailing zero-suffix. -/
theorem lotz_coordinates_sum_le {n : Nat}
    (x : ECRuntime.BitString n) :
    (lotz x).1 + (lotz x).2 ≤ n := by
  have ha : (lotz x).1 ≤ n := (lotz_coordinates_le x).1
  have hb : (lotz x).2 ≤ n := (lotz_coordinates_le x).2
  by_contra hnot
  have hsum : n < (lotz x).1 + (lotz x).2 := by omega
  have hbpos : 0 < (lotz x).2 := by omega
  let i : Fin n := ⟨n - (lotz x).2, by omega⟩
  -- Expose both index identities to Presburger arithmetic. Without these,
  -- omega treats the reversed Fin index as an unrelated natural number.
  have hiVal : i.val = n - (lotz x).2 := rfl
  have hiRevVal : i.rev.val = n - (i.val + 1) := rfl
  have hrev : i.val + i.rev.val + 1 = n := by
    change i.val + (n - (i.val + 1)) + 1 = n
    omega
  have hprefix : x i = true :=
    ECRuntime.bit_eq_true_of_lt_leadingOnes x i (by
      change i.val < (lotz x).1
      omega)
  have hsuffix : reversedComplement x i.rev = true :=
    ECRuntime.bit_eq_true_of_lt_leadingOnes (reversedComplement x) i.rev (by
      change i.rev.val < (lotz x).2
      omega)
  simp [reversedComplement, hprefix] at hsuffix

/-- Every canonical LOTZ vector is globally nondominated in the actual
binary search space, not just among other canonical representatives. -/
theorem lotz_canonical_global_pareto (n k : Nat) (hk : k ≤ n)
    (offspring : ECRuntime.BitString n) :
    ¬ strictDominates (lotz offspring) (lotz (canonicalLOTZ n k)) := by
  intro hdom
  have hcanonical := lotz_canonicalLOTZ n k hk
  rw [hcanonical] at hdom
  obtain ⟨hweak, hne⟩ := hdom
  have hdomfirst : k ≤ (lotz offspring).1 := hweak.1
  have hdomsecond : n - k ≤ (lotz offspring).2 := hweak.2
  have hsum := lotz_coordinates_sum_le offspring
  have hfirst : (lotz offspring).1 = k := by omega
  have hsecond : (lotz offspring).2 = n - k := by omega
  exact hne (Prod.ext hfirst hsecond)

/-- Any globally nondominated incumbent survives an actual SEMO
selection step, irrespective of the other resident genotypes. -/
theorem semoSelect_retains_globally_pareto {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child incumbent : ECRuntime.BitString n)
    (hmem : incumbent ∈ population)
    (hpareto : ∀ candidate : ECRuntime.BitString n,
      ¬ strictDominates (fitness candidate) (fitness incumbent)) :
    incumbent ∈ semoSelect fitness population child := by
  classical
  by_cases hreject : ∃ parent ∈ population,
      weakDominates (fitness parent) (fitness child)
  · simpa [semoSelect, hreject] using hmem
  · have hkeep : incumbent ∈ population.filter
        (fun parent => ¬ strictDominates (fitness child) (fitness parent)) :=
      Finset.mem_filter.mpr ⟨hmem, hpareto child⟩
    simp [semoSelect, hreject, hkeep]

/-- One canonical LOTZ front representative, once discovered, remains
present under every possible SEMO parent/bit selection, even if the archive
is no longer a contiguous canonical interval. -/
theorem canonicalLOTZ_persistent_under_semo {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) (k : Nat) (hk : k ≤ n)
    (hmem : canonicalLOTZ n k ∈ population) :
    canonicalLOTZ n k ∈ semoSelect lotz population child := by
  exact semoSelect_retains_globally_pareto lotz population child
    (canonicalLOTZ n k) hmem
    (lotz_canonical_global_pareto n k hk)

/-- Coverage by actual canonical genotypes is absorbing under every SEMO
step. This removes the need to prove closure of the canonical-*interval*
family in order to retain already discovered Pareto points. -/
theorem canonicalLOTZ_full_coverage_persistent {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hfull : ∀ k : Nat, k ≤ n → canonicalLOTZ n k ∈ population) :
    lotzFullFront (n := n) (lotzImage (semoSelect lotz population child)) := by
  classical
  intro k hk
  exact Finset.mem_image.mpr
    ⟨canonicalLOTZ n k,
      canonicalLOTZ_persistent_under_semo population child k hk (hfull k hk),
      lotz_canonicalLOTZ n k hk⟩

end ECRuntimeMOCO
