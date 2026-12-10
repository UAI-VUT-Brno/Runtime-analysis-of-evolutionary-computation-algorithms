import ECRuntimeMOCO.CauchyTournamentRankBound

/-!
C2: exactly-k selection is the missing finite combinatorial ingredient
for the real EP tournament kernel. This theorem proves the no-oversampling
half for the ACTUAL rank-threshold selector, using previously audited
strict-total comparison and rank injectivity. The matching lower bound,
continuous mutation coupling and source-convention audit remain open.
The index tie-break is explicit and not yet identified with the publication.
-/
namespace ECRuntimeMOCO

/-- The index-completed rank-threshold rule cannot select more than k
contestants. This uses actual rank injectivity, not an arbitrary selector. -/
theorem epTournamentTopK_card_le (k : Nat)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (epTournamentTopK k fitness draw).card ≤ k := by
  classical
  let chosen := epTournamentTopK k fitness draw
  let rankFin : {a : Fin (2 * k) // a ∈ chosen} → Fin k :=
    fun a => ⟨epTournamentRank fitness draw a.val, by
      exact (Finset.mem_filter.mp a.property).2⟩
  have hrank : Function.Injective rankFin := by
    intro a b hab
    apply Subtype.ext
    apply epTournamentIndexOutranks_rank_injective fitness draw
    exact congrArg Fin.val hab
  have hcard := Fintype.card_le_of_injective rankFin hrank
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

end ECRuntimeMOCO
