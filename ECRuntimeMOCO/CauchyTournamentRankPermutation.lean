import ECRuntimeMOCO.CauchyTournamentRankBound
import Mathlib.Data.Fintype.Card

/-! C2: the actual wins/fitness/index-completed tournament rank is a
permutation of the contestant positions. This is the finite combinatorial
bridge needed for an exact-k cardinality proof, but not a source-paper
certificate for the unspecified tie policy. -/
namespace ECRuntimeMOCO

/-- Each possible rank occurs exactly once under the actual index-completed
strict tournament order, with the ranked population unchanged. -/
theorem epTournamentRank_fin_bijective {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N)) :
    Function.Bijective (fun a : Fin N =>
      (⟨epTournamentRank fitness draw a,
        epTournamentRank_lt_card fitness draw a⟩ : Fin N)) := by
  classical
  have hinj : Function.Injective (fun a : Fin N =>
      (⟨epTournamentRank fitness draw a,
        epTournamentRank_lt_card fitness draw a⟩ : Fin N)) := by
    intro a b hab
    apply epTournamentIndexOutranks_rank_injective fitness draw
    exact congrArg Fin.val hab
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

end ECRuntimeMOCO
