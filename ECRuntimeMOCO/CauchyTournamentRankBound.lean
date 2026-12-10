import ECRuntimeMOCO.CauchyTournamentRankMonotonic

/-! C2 source tournament: ranks of all actual 2k contestants are
bounded by the number of contestants. Together with certified
injectivity, this is the finite-permutation prerequisite for proving
that rank-threshold survivor selection retains exactly k contestants.
The final complete-tie index convention remains an explicit discrepancy
from the publication, not a claimed source equivalence. -/
namespace ECRuntimeMOCO

/-- Every contestant appears in the global rank order strictly before N. -/
theorem epTournamentRank_lt_card {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a : Fin N) : epTournamentRank fitness draw a < N := by
  classical
  let earlier : Finset (Fin N) := Finset.univ.filter
    (fun b => epTournamentIndexOutranks fitness draw b a)
  have hsubset : earlier ⊆ Finset.univ := Finset.subset_univ _
  have hnot : a ∉ earlier := by
    intro h
    exact epTournamentIndexOutranks_irrefl fitness draw a
      (Finset.mem_filter.mp h).2
  have hproper : earlier ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset hsubset).2
      ⟨a, Finset.mem_univ _, hnot⟩
  have hcard := Finset.card_lt_card hproper
  have hcard' : earlier.card < N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  simpa only [epTournamentRank, earlier, epTournamentIndexOutranks] using hcard'

end ECRuntimeMOCO
