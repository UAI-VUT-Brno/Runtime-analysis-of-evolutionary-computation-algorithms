import ECRuntimeMOCO.CauchyTournamentIndexOrderTransitive
import ECRuntimeMOCO.CauchyTournamentSurvivorPushforward

/-!
C2-B3 source tournament critical dependency: strict monotonicity of the
actual win-count/fitness/index-completed rank. A wins-first tournament
strict total order gives an *injective rank*, the key missing step before
proving that exactly k contestants survive the original 2k tournament.
The index tie completion remains a documented source-paper modeling choice.
-/
namespace ECRuntimeMOCO

/-- If contestant a outranks b, then there are strictly fewer contestants
ranked ahead of a than ahead of b. This uses transitivity, irreflexivity,
and Finset's strict-subset cardinality theorem. -/
theorem epTournamentIndexOutranks_rank_lt {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a b : Fin N)
    (hab : epTournamentIndexOutranks fitness draw a b) :
    epTournamentRank fitness draw a < epTournamentRank fitness draw b := by
  classical
  let pa : Finset (Fin N) := Finset.univ.filter
    (fun x => epTournamentIndexOutranks fitness draw x a)
  let pb : Finset (Fin N) := Finset.univ.filter
    (fun x => epTournamentIndexOutranks fitness draw x b)
  have ha : epTournamentRank fitness draw a = pa.card := by
    simp only [epTournamentRank, pa, epTournamentIndexOutranks]
  have hb : epTournamentRank fitness draw b = pb.card := by
    simp only [epTournamentRank, pb, epTournamentIndexOutranks]
  rw [ha, hb]
  have hsubset : pa ⊆ pb := by
    intro x hx
    have hxa : epTournamentIndexOutranks fitness draw x a :=
      (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      epTournamentIndexOutranks_trans fitness draw x a b hxa hab⟩
  have hproper : pa ⊂ pb :=
    (Finset.ssubset_iff_of_subset hsubset).2
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by
        intro ha
        exact epTournamentIndexOutranks_irrefl fitness draw a
          (Finset.mem_filter.mp ha).2⟩
  exact Finset.card_lt_card hproper


/-- The actual index-completed tournament ranking assigns distinct ranks to
distinct contestants. This is the finite-order fact needed before deriving
exactly k survivors from the rank threshold k. -/
theorem epTournamentIndexOutranks_rank_injective {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N)) :
    Function.Injective (epTournamentRank fitness draw) := by
  intro a b hrank
  by_contra hne
  rcases epTournamentIndexOutranks_total fitness draw a b hne with hab | hba
  · have hlt := epTournamentIndexOutranks_rank_lt fitness draw a b hab
    omega
  · have hlt := epTournamentIndexOutranks_rank_lt fitness draw b a hba
    omega

end ECRuntimeMOCO
