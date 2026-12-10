import ECRuntimeMOCO.CauchyTournamentFullOpponentMass

/-!
C2-B3, pass A: the published EP tournament jointly samples a legal
distinct, self-excluding opponent set for each of 2k contestants. The
candidate joint law is the product of the independently normalized
per-contestant masses (not with-replacement sampling). The present theorem
establishes the exact support property; product normalization, score
pushforward, survivor ties and the source's fitness orientation are still
open obligations. No artificial elitist replacement is made.

Pass B: use the proven full-support per-contestant weight and Mathlib's
finite product identity `Finset.prod_eq_zero` via `Finset.prod_eq_zero`.
-/
namespace ECRuntimeMOCO

/-- Actual joint opponent-set mass candidate; each contestant has its own
legal self-excluding draw support. -/
noncomputable def epTournamentJointOpponentWeight (k q : Nat)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) : Real :=
  ∏ a : Fin (2 * k), epTournamentOpponentUniformWeight k q a (draw a)

/-- An illegal draw for even one contestant has exactly zero joint mass. -/
theorem epTournamentJointOpponentWeight_zero_of_illegal (k q : Nat)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (a : Fin (2 * k))
    (hbad : draw a ∉ epTournamentLegalOpponentSets k q a) :
    epTournamentJointOpponentWeight k q draw = 0 := by
  classical
  unfold epTournamentJointOpponentWeight
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [epTournamentOpponentUniformWeight, hbad]

end ECRuntimeMOCO
