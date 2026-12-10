import ECRuntimeMOCO.CauchyTournamentBestRetention
import ECRuntimeMOCO.CauchyTournamentSurvivorLaw

/-!
# C2-B3u: strict-best support for the actual randomized EP tournament

Pass A. For every legal independent q-opponent draw, the uniquely fittest
contestant wins all sampled comparisons and is in the actual top-k ranked
survivors (the repaired B3t theorem). If an output set omits that contestant,
then every legal draw has zero contribution to its pushforward mass. Every
illegal draw has zero mass by the already certified joint opponent support.
Hence the *genuine* randomized survivor PMF assigns zero probability to any
survivor set omitting the unique strict maximum. This is a stochastic
selection fact, not an assumed elitist surrogate or a statement that any
near-optimum offspring survives. Source's score direction and final score
tie policy remain explicit discrepancies.

Pass B. Reuse the true draw mass `epTournamentJointOpponentWeight_zero_of_illegal`,
`epTournamentTopK_contains_strictBest`, and the audited pushforward PMF.
Await HPC build, exact type checks, and full transitive axiom audit.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- A randomly drawn legal tournament has zero survivor probability for any
set that omits its unique strict fitness maximum. -/
theorem epTournamentSurvivorPMF_zero_of_missing_strictBest (k q : Nat)
    (hk : 0 < k) (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (a : Fin (2 * k))
    (hbest : ∀ b, b ≠ a → fitness b < fitness a)
    (survivors : Finset (Fin (2 * k)))
    (hmissing : a ∉ survivors) :
    epTournamentSurvivorPMF k q fitness hadmissible survivors = 0 := by
  classical
  rw [epTournamentSurvivorPMF_apply]
  have hzero : epTournamentSurvivorMass k q fitness survivors = 0 := by
    unfold epTournamentSurvivorMass
    apply Finset.sum_eq_zero
    intro draw _
    by_cases hlegal : ∀ b : Fin (2 * k),
        draw b ∈ epTournamentLegalOpponentSets k q b
    · have hretained := epTournamentTopK_contains_strictBest
        k q hk fitness draw hlegal a hbest
      have hne : epTournamentTopK k fitness draw ≠ survivors := by
        intro heq
        exact hmissing (heq ▸ hretained)
      simp [hne]
    · push Not at hlegal
      rcases hlegal with ⟨b, hb⟩
      have hw := epTournamentJointOpponentWeight_zero_of_illegal
        k q draw b hb
      by_cases heq : epTournamentTopK k fitness draw = survivors
      · simp [heq, hw]
      · simp [heq]
  rw [hzero]
  simp

end ECRuntimeMOCO
