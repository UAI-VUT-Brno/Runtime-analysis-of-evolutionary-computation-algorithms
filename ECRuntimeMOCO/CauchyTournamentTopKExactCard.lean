import ECRuntimeMOCO.CauchyTournamentRankPermutation
import ECRuntimeMOCO.CauchyTournamentTopKCardBound

/-! C2 critical combinatorial obligation: the actual index-completed
wins/fitness-ranked tournament selects exactly k survivors from 2k
contestants. Its index tie convention is explicit and still requires a
source-paper audit. This theorem does not replace the continuous mutation
operator or claim that the original paper prescribed index-based ties. -/
namespace ECRuntimeMOCO

/-- The true rank-threshold survivor set has exactly k members for any
fitness values and joint opponent draw, including complete score ties. -/
theorem epTournamentTopK_card_eq (k : Nat)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (epTournamentTopK k fitness draw).card = k := by
  classical
  let chosen := epTournamentTopK k fitness draw
  let toFin : {a : Fin (2 * k) // a ∈ chosen} → Fin k :=
    fun a => ⟨epTournamentRank fitness draw a.val,
      (Finset.mem_filter.mp a.property).2⟩
  have hinj : Function.Injective toFin := by
    intro a b hab
    apply Subtype.ext
    apply epTournamentIndexOutranks_rank_injective fitness draw
    exact congrArg Fin.val hab
  have hbij := epTournamentRank_fin_bijective fitness draw
  have hsurj : Function.Surjective toFin := by
    intro b
    have hb : b.val < 2 * k := by omega
    obtain ⟨a, ha⟩ := hbij.2 (⟨b.val, hb⟩ : Fin (2 * k))
    have hval : epTournamentRank fitness draw a = b.val :=
      congrArg Fin.val ha
    have hlt : epTournamentRank fitness draw a < k := by
      rw [hval]
      exact b.isLt
    refine ⟨⟨a, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · apply Fin.ext
      exact hval
  have heq : Fintype.card {a : Fin (2 * k) // a ∈ chosen} = k := by
    calc
      Fintype.card {a : Fin (2 * k) // a ∈ chosen} =
          Fintype.card (Fin k) :=
        Fintype.card_congr (Equiv.ofBijective toFin ⟨hinj, hsurj⟩)
      _ = k := Fintype.card_fin k
  simpa only [Fintype.card_coe, chosen] using heq

end ECRuntimeMOCO
