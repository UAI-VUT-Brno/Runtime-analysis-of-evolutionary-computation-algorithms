import ECRuntimeMOCO.CauchyTournamentTiedOptimumLoss

/-!
C2-B4h: a certified-source counterexample to universal exact-best
retention, phrased at the actual probability-support level.  This
consequence of the owner-audited Proof137 witness rejects an unjustified
absorbing-event inference under tied optima.  It does NOT claim that the
original paper asserted almost-sure loss, nor does it change the accepted
fitness = -objective author correction.

A corrected C2 convergence theorem must either avoid this retention premise,
restrict the target/selection protocol with a source-supported hypothesis,
or establish a different nonabsorbing hitting argument.
-/
namespace ECRuntimeMOCO

/-- A positive-probability legal tournament draw refutes the unconditional
statement that at least one of two tied globally best contestants survives.
The actual joint opponent weight, rather than an artificial independent
selection of survivor indices, is used in the quantified counterexample. -/
theorem epTournament_not_universally_best_retaining :
    ¬ ∀ draw : Fin 6 → Finset (Fin 6),
      0 < epTournamentJointOpponentWeight 3 1 draw →
      (0 : Fin 6) ∈ epTournamentTopK 3
          epTiedOptimumWitnessFitness draw ∨
      (1 : Fin 6) ∈ epTournamentTopK 3
          epTiedOptimumWitnessFitness draw := by
  intro h
  have hret := h epTiedOptimumWitnessDraw
    epTiedOptimumWitnessDraw_positive_mass
  obtain ⟨hlose0, hlose1⟩ := epTiedOptimumWitness_loses_all_best
  exact hret.elim hlose0 hlose1

end ECRuntimeMOCO
