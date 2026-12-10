import ECRuntimeMOCO.CauchyTournamentCompleteTieOrder

/-!
C2 B3: a total comparison alone is insufficient to conclude
`epTournamentTopK.card = k`. The explicitly index-completed tournament
order must also be irreflexive and transitive. These are true for the
lexicographic wins/fitness/index ranking on the source opponent draws.
The source's unspecified complete-tie convention remains unresolved.
-/
namespace ECRuntimeMOCO

/-- The index-completed score comparison never ranks a contestant above
itself. -/
theorem epTournamentIndexOutranks_irrefl {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a : Fin N) : ¬ epTournamentIndexOutranks fitness draw a a := by
  intro h
  rcases h with hscore | ⟨_, _, hidx⟩
  · exact epTournamentOutranks_irrefl fitness draw a hscore
  · exact (lt_irrefl _) hidx

/-- Transitivity of wins-first, fitness-second, index-final tournament
comparison: needed for exact-k survivors and the actual selection kernel. -/
theorem epTournamentIndexOutranks_trans {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a b c : Fin N)
    (hab : epTournamentIndexOutranks fitness draw a b)
    (hbc : epTournamentIndexOutranks fitness draw b c) :
    epTournamentIndexOutranks fitness draw a c := by
  rcases hab with hab | ⟨hwab, hfab, hiab⟩
  · rcases hbc with hbc | ⟨hwbc, hfbc, _⟩
    · exact Or.inl (epTournamentOutranks_trans fitness draw a b c hab hbc)
    · rcases hab with hab | ⟨hw, hf⟩
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inl (Or.inr ⟨by omega, by simpa [hfbc] using hf⟩)
  · rcases hbc with hbc | ⟨hwbc, hfbc, hibc⟩
    · rcases hbc with hbc | ⟨hw, hf⟩
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inl (Or.inr ⟨by omega, by simpa [hfab] using hf⟩)
    · exact Or.inr ⟨hwab.trans hwbc, hfab.trans hfbc, lt_trans hiab hibc⟩

end ECRuntimeMOCO
