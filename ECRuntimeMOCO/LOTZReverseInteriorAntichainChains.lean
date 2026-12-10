import ECRuntimeMOCO.LOTZCanonicalReverseObjectiveGeometry
import ECRuntimeMOCO.LOTZSEMOAntichainPreservation

/-!
# M2-B5f — no simultaneous interior reverse neighbors in an actual LOTZ antichain

Pass A (mathematics). To propose a missing canonical point by one bit,
all actual SEMO parents are one-bit reverse neighbors. For two distinct
left-interior flips i<j with j+1<k, the j-neighbor has strictly more
leading ones and the *same* trailing-zero count. Dually, two distinct
right-interior flips k<i<j have the same leading-one count, while the
i-neighbor has strictly more trailing zeros. Hence either pair is
strictly comparable in the source biobjective order and cannot coexist
in any genuinely nondominated genotype archive. These are genuine
noncanonical genotypes, not a canonical-only replacement model.

The boundary neighbors at k-1 and k are not covered by these interior
statements; their separate objective values are established by the
previously certified canonical-flip lemmas. The full at-most-two bound,
process-level hitting hazards and the Omega(n^3) result remain open.

Pass B (Lean). Reuse certified reverse-neighbor objective coordinates,
actual `IsArchiveAntichain` and `populationImage`; no new axioms or
algorithm-specific assumptions. HPC compilation/type/axiom audit pending.
-/

namespace ECRuntimeMOCO

/-- Two different left-interior possible proposers of a canonical LOTZ
point are strictly ordered by the genuine LOTZ objectives. -/
theorem lotzCanonical_leftInterior_reverse_strictDominates {n k : Nat}
    (hk : k ≤ n) (i j : Fin n)
    (hi : i.val + 1 < k) (hj : j.val + 1 < k)
    (hij : i.val < j.val) :
    strictDominates
      (lotz (oneBitOffspring (canonicalLOTZ n k) j))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) := by
  have hli := lotzCanonical_reverse_left_leading hk i (by omega)
  have hlj := lotzCanonical_reverse_left_leading hk j (by omega)
  have hti := lotzCanonical_reverse_left_interior_trailing hk i hi
  have htj := lotzCanonical_reverse_left_interior_trailing hk j hj
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [hli, hlj] using (Nat.le_of_lt hij)
  · simpa only [hti, htj] using (le_rfl : n - k ≤ n - k)
  · intro heq
    have hfirst := congrArg Prod.fst heq
    rw [hlj, hli] at hfirst
    omega

/-- Two different right-interior possible proposers of a canonical LOTZ
point are strictly ordered by the genuine LOTZ objectives. -/
theorem lotzCanonical_rightInterior_reverse_strictDominates {n k : Nat}
    (hk : k ≤ n) (i j : Fin n)
    (hi : k < i.val) (hj : k < j.val)
    (hij : i.val < j.val) :
    strictDominates
      (lotz (oneBitOffspring (canonicalLOTZ n k) i))
      (lotz (oneBitOffspring (canonicalLOTZ n k) j)) := by
  have hli := lotzCanonical_reverse_right_interior_leading hk i hi
  have hlj := lotzCanonical_reverse_right_interior_leading hk j hj
  have hti := lotzCanonical_reverse_right_trailing hk i (by omega)
  have htj := lotzCanonical_reverse_right_trailing hk j (by omega)
  have hrev : j.rev.val < i.rev.val := by
    have hrevI : i.val + i.rev.val + 1 = n := by
      change i.val + (n - (i.val + 1)) + 1 = n
      omega
    have hrevJ : j.val + j.rev.val + 1 = n := by
      change j.val + (n - (j.val + 1)) + 1 = n
      omega
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [hlj, hli] using (le_rfl : k ≤ k)
  · simpa only [htj, hti] using (Nat.le_of_lt hrev)
  · intro heq
    have hsecond := congrArg Prod.snd heq
    rw [hti, htj] at hsecond
    omega

/-- An actual SEMO Pareto-antichain population cannot contain two
left-interior reverse neighbors of the same canonical target. -/
theorem lotzCanonical_leftInterior_not_both_mem {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (i j : Fin n) (hi : i.val + 1 < k) (hj : j.val + 1 < k)
    (hij : i.val < j.val)
    (hmemI : oneBitOffspring (canonicalLOTZ n k) i ∈ population)
    (hmemJ : oneBitOffspring (canonicalLOTZ n k) j ∈ population) : False := by
  classical
  have ha : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
      populationImage lotz population := by
    change _ ∈ population.image lotz
    exact Finset.mem_image.mpr ⟨_, hmemI, rfl⟩
  have hb : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
      populationImage lotz population := by
    change _ ∈ population.image lotz
    exact Finset.mem_image.mpr ⟨_, hmemJ, rfl⟩
  exact hanti _ ha _ hb
    (lotzCanonical_leftInterior_reverse_strictDominates hk i j hi hj hij)

/-- An actual SEMO Pareto-antichain population cannot contain two
right-interior reverse neighbors of the same canonical target. -/
theorem lotzCanonical_rightInterior_not_both_mem {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (i j : Fin n) (hi : k < i.val) (hj : k < j.val)
    (hij : i.val < j.val)
    (hmemI : oneBitOffspring (canonicalLOTZ n k) i ∈ population)
    (hmemJ : oneBitOffspring (canonicalLOTZ n k) j ∈ population) : False := by
  classical
  have ha : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
      populationImage lotz population := by
    change _ ∈ population.image lotz
    exact Finset.mem_image.mpr ⟨_, hmemI, rfl⟩
  have hb : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
      populationImage lotz population := by
    change _ ∈ population.image lotz
    exact Finset.mem_image.mpr ⟨_, hmemJ, rfl⟩
  exact hanti _ hb _ ha
    (lotzCanonical_rightInterior_reverse_strictDominates hk i j hi hj hij)

end ECRuntimeMOCO
