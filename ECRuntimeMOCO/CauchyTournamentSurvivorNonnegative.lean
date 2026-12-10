import ECRuntimeMOCO.CauchyTournamentSurvivorPushforward

/-!
C2-B3: the certified unit-mass survivor distribution must also be
nonnegative before it can be used as a genuine randomized survivor kernel.
Reuse the original product-form opponent law and the repository's audited
finite pushforward nonnegativity theorem; never substitute elitist selection.
-/
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Uniform full-space opponent-set weights are nonnegative. -/
theorem epTournamentOpponentUniformWeight_nonneg
    (k q : Nat) (a : Fin (2 * k)) (s : Finset (Fin (2 * k))) :
    0 ≤ epTournamentOpponentUniformWeight k q a s := by
  unfold epTournamentOpponentUniformWeight
  split_ifs <;> positivity

/-- Independence between opponent draws produces a nonnegative joint mass. -/
theorem epTournamentJointOpponentWeight_nonneg
    (k q : Nat) (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    0 ≤ epTournamentJointOpponentWeight k q draw := by
  unfold epTournamentJointOpponentWeight
  apply Finset.prod_nonneg
  intro a _
  exact epTournamentOpponentUniformWeight_nonneg k q a (draw a)

/-- The rank-based actual tournament survivor mass is nonnegative. -/
theorem epTournamentSurvivorMass_nonneg
    (k q : Nat) (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k))) :
    0 ≤ epTournamentSurvivorMass k q fitness survivors := by
  classical
  change 0 ≤ ECRuntime.pushforwardWeight
    (epTournamentJointOpponentWeight k q)
    (epTournamentTopK k fitness) survivors
  exact ECRuntime.pushforwardWeight_nonneg
    (epTournamentJointOpponentWeight k q) (epTournamentTopK k fitness)
    (epTournamentJointOpponentWeight_nonneg k q) survivors

end ECRuntimeMOCO
