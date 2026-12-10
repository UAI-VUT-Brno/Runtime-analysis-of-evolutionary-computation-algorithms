import ECRuntimeMOCO.LOTZCanonicalUniqueness
import ECRuntimeMOCO.OneMinMaxGlobalProgress

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 592

As soon as an arbitrary SEMO population contains one canonical LOTZ point,
any incomplete canonical front has an occupied canonical point next to an
unoccupied canonical point. Combining this discrete connectivity fact with
the exact canonical-parent bit-flip probabilities provides a strict progress
transition, without assuming canonical-interval closure or excluding
noncanonical residents. Reaching the *first* canonical point from an
arbitrary population remains a distinct obligation.
-/

namespace ECRuntimeMOCO

/-- The finite set of canonical indices, viewed as natural numbers. -/
noncomputable def lotzCoveredLevels {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Finset Nat :=
  (lotzSeenCanonicalIndices population).image Fin.val

/-- Canonical level membership is exactly genotype membership. -/
theorem lotzCoveredLevels_mem_iff {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hk : k ≤ n) :
    k ∈ lotzCoveredLevels population ↔ canonicalLOTZ n k ∈ population := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi, hval⟩ := Finset.mem_image.mp h
    have hcanon : canonicalLOTZ n i.val ∈ population := by
      simp only [lotzSeenCanonicalIndices, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      exact hi
    simpa only [hval] using hcanon
  · intro hmem
    let i : Fin (n + 1) := ⟨k, by omega⟩
    have hi : i ∈ lotzSeenCanonicalIndices population := by
      simp only [lotzSeenCanonicalIndices, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hmem
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- Every level listed by `lotzCoveredLevels` lies between 0 and n. -/
theorem lotzCoveredLevels_le {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hmem : k ∈ lotzCoveredLevels population) : k ≤ n := by
  obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hmem
  have hi : i.val < n + 1 := i.isLt
  omega

/-- If at least one canonical LOTZ point is in the population, but some
canonical point is still missing, there is an actual SEMO successor with
strictly smaller canonical deficit and mass at least 1/(|P| n). -/
theorem lotz_any_partial_canonical_population_progress {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hseed : ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  classical
  have hoccupied : (lotzCoveredLevels population).Nonempty := by
    obtain ⟨k, hk, hmem⟩ := hseed
    exact ⟨k, (lotzCoveredLevels_mem_iff population k hk).2 hmem⟩
  have hgap : ∃ j : Nat, j ≤ n ∧ j ∉ lotzCoveredLevels population := by
    obtain ⟨j, hj, hnot⟩ := hmissing
    exact ⟨j, hj, fun hmem => hnot
      ((lotzCoveredLevels_mem_iff population j hj).1 hmem)⟩
  rcases finiteWeightSet_missing_adjacent n
      (lotzCoveredLevels population) hoccupied hgap with
      ⟨k, hk, hmem, hnot⟩ | ⟨k, hkpos, hmem, hnot⟩
  · have hparent : canonicalLOTZ n k ∈ population :=
      (lotzCoveredLevels_mem_iff population k (Nat.le_of_lt hk)).1 hmem
    have hfresh : canonicalLOTZ n (k + 1) ∉ population := by
      intro hchild
      exact hnot ((lotzCoveredLevels_mem_iff population (k + 1)
        (Nat.succ_le_of_lt hk)).2 hchild)
    obtain ⟨next, _, hmass, hdrop⟩ :=
      canonicalLOTZ_upper_progress_any_population
        population k hk hparent hfresh
    exact ⟨next, hmass, hdrop⟩
  · have hkle : k ≤ n := lotzCoveredLevels_le population k hmem
    have hkprev : k - 1 < n := by omega
    have hparent : canonicalLOTZ n ((k - 1) + 1) ∈ population := by
      have hcanon := (lotzCoveredLevels_mem_iff population k hkle).1 hmem
      simpa [Nat.sub_add_cancel hkpos] using hcanon
    have hfresh : canonicalLOTZ n (k - 1) ∉ population := by
      intro hchild
      exact hnot ((lotzCoveredLevels_mem_iff population (k - 1)
        (by omega)).2 hchild)
    obtain ⟨next, _, hmass, hdrop⟩ :=
      canonicalLOTZ_lower_progress_any_population
        population (k - 1) hkprev hparent hfresh
    exact ⟨next, hmass, hdrop⟩

end ECRuntimeMOCO
