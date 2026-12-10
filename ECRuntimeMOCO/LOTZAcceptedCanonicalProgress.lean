import ECRuntimeMOCO.LOTZCanonicalCoveragePotential

/-!
# M2 / Laumanns--Thiele--Zitzler, Stage 582: actual canonical progress

The actual population need not be a canonical interval. This lemma proves
that an accepted, previously unseen canonical LOTZ offspring reduces the
missing-canonical-level potential strictly while retaining all old
canonical levels. The remaining question is quantitative probability of
such an accepted offspring from arbitrary reachable populations.
-/

namespace ECRuntimeMOCO

/-- If a fresh canonical Pareto point is accepted into an arbitrary SEMO
population, the number of unseen canonical indices strictly decreases.
Acceptance is explicitly required; its probability is a separate lemma. -/
theorem lotzMissingCanonicalCount_strict_of_accepted_fresh
    {n : Nat} (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hk : k ≤ n)
    (hnew : canonicalLOTZ n k ∉ population)
    (haccepted : ∀ parent ∈ population,
      ¬ weakDominates (lotz parent) (lotz (canonicalLOTZ n k))) :
    lotzMissingCanonicalCount
      (semoSelect lotz population (canonicalLOTZ n k)) <
        lotzMissingCanonicalCount population := by
  classical
  let i : Fin (n + 1) := ⟨k, by omega⟩
  have hi_old : i ∉ lotzSeenCanonicalIndices population := by
    change i ∉ Finset.univ.filter
      (fun j : Fin (n + 1) => canonicalLOTZ n j.val ∈ population)
    simpa [i] using hnew
  have hi_new : i ∈ lotzSeenCanonicalIndices
      (semoSelect lotz population (canonicalLOTZ n k)) := by
    change i ∈ Finset.univ.filter
      (fun j : Fin (n + 1) =>
        canonicalLOTZ n j.val ∈
          semoSelect lotz population (canonicalLOTZ n k))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change canonicalLOTZ n k ∈
      semoSelect lotz population (canonicalLOTZ n k)
    have hreject : ¬ ∃ parent ∈ population,
        weakDominates (lotz parent) (lotz (canonicalLOTZ n k)) := by
      rintro ⟨parent, hp, hdom⟩
      exact haccepted parent hp hdom
    simp [semoSelect, hreject]
  have hsubset : insert i (lotzSeenCanonicalIndices population) ⊆
      lotzSeenCanonicalIndices
        (semoSelect lotz population (canonicalLOTZ n k)) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hmem
    · exact hi_new
    · exact lotzSeenCanonicalIndices_select_subset
        population (canonicalLOTZ n k) hmem
  have hcard : (lotzSeenCanonicalIndices population).card + 1 ≤
      (lotzSeenCanonicalIndices
        (semoSelect lotz population (canonicalLOTZ n k))).card := by
    have hins : (insert i (lotzSeenCanonicalIndices population)).card =
        (lotzSeenCanonicalIndices population).card + 1 :=
      Finset.card_insert_of_notMem hi_old
    calc
      (lotzSeenCanonicalIndices population).card + 1 =
          (insert i (lotzSeenCanonicalIndices population)).card := hins.symm
      _ ≤ _ := Finset.card_le_card hsubset
  have hnewBound :
      (lotzSeenCanonicalIndices
        (semoSelect lotz population (canonicalLOTZ n k))).card ≤
          n + 1 := by
    change (Finset.univ.filter
      (fun j : Fin (n + 1) =>
        canonicalLOTZ n j.val ∈
          semoSelect lotz population (canonicalLOTZ n k))).card ≤ n + 1
    calc
      _ ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = n + 1 := by simp
  unfold lotzMissingCanonicalCount
  omega

end ECRuntimeMOCO
