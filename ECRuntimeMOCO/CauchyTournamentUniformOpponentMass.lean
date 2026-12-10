import ECRuntimeMOCO.CauchyTournamentOpponentSampling

/-!
C2 B3, pass A. For each of 2k competitors, the paper samples q distinct
opponents excluding the competitor. The actual finite support is the
previously certified powersetCard, not q independent draws with replacement.
Give every legal support point an equal probability and prove normalization
when the support is nonempty. The random draw and the final top-k survivor
kernel are still open; no unapproved all-score-ties rule is introduced.
Pass B. Reuse the certified legal-support definition and finite sum identities.
-/
namespace ECRuntimeMOCO

/-- Explicit discrete uniform mass on the paper's distinct-opponent support.
For an empty support all weights are zero; admissibility is required below. -/
noncomputable def epTournamentOpponentUniformWeight
    (k q : Nat) (a : Fin (2 * k)) (s : Finset (Fin (2 * k))) : Real :=
  if s ∈ epTournamentLegalOpponentSets k q a then
    1 / ((epTournamentLegalOpponentSets k q a).card : Real) else 0

/-- The legal opponent draw has total mass one whenever it is nonempty.
This is the finite normalization prerequisite for a genuine sampling PMF. -/
theorem epTournamentOpponentUniformWeight_normalized
    (k q : Nat) (a : Fin (2 * k))
    (hlegal : (epTournamentLegalOpponentSets k q a).Nonempty) :
    (∑ s ∈ epTournamentLegalOpponentSets k q a,
      epTournamentOpponentUniformWeight k q a s) = 1 := by
  classical
  let choices := epTournamentLegalOpponentSets k q a
  have hpos : (0 : Real) < (choices.card : Real) := by
    exact_mod_cast Finset.card_pos.mpr hlegal
  have hne : (choices.card : Real) ≠ 0 := ne_of_gt hpos
  have hsum : (∑ s ∈ choices, epTournamentOpponentUniformWeight k q a s) =
      (choices.card : Real) * (1 / (choices.card : Real)) := by
    simp [epTournamentOpponentUniformWeight, choices]
  calc
    (∑ s ∈ epTournamentLegalOpponentSets k q a,
      epTournamentOpponentUniformWeight k q a s) =
      (choices.card : Real) * (1 / (choices.card : Real)) := hsum
    _ = 1 := by field_simp

end ECRuntimeMOCO
