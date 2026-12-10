import ECRuntimeMOCO.CauchyTournamentScoreLaw

/-!
# C2 — transitive ranking relation for the source EP tournament scores

Pass A. For any fixed legitimate opponent draw, the paper's strict
wins-first, fitness-second comparison is irreflexive and transitive.
These facts are necessary before selecting the top k competitors.
The random opponent law and treatment of fully equal scores are NOT
silently replaced with elitist selection or an arbitrary tie policy.
The paper's higher-fitness/minimization discrepancy remains explicit.

Pass B. Reuse the certified score definition; arithmetic reasoning on
natural-number win counts and transitivity of real fitness order.
-/
namespace ECRuntimeMOCO

/-- No competitor outranks itself under strict tournament scoring. -/
theorem epTournamentOutranks_irrefl {N : Nat}
    (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a : Fin N) :
    ¬ epTournamentOutranks fitness opponents a a := by
  intro h
  rcases h with h | h
  · exact (lt_irrefl _ ) h
  · exact (lt_irrefl _) h.2

/-- The original strict wins-first / fitness-second rank is transitive,
independently of how opponent sets were sampled. -/
theorem epTournamentOutranks_trans {N : Nat}
    (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a b c : Fin N)
    (hab : epTournamentOutranks fitness opponents a b)
    (hbc : epTournamentOutranks fitness opponents b c) :
    epTournamentOutranks fitness opponents a c := by
  rcases hab with hab | ⟨hwab, hfab⟩
  · rcases hbc with hbc | ⟨hwbc, _⟩
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (by omega)
  · rcases hbc with hbc | ⟨hwbc, hfbc⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hwab.trans hwbc, lt_trans hfbc hfab⟩

end ECRuntimeMOCO
