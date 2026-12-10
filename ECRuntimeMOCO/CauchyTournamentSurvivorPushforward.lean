import ECRuntimeMOCO.CauchyTournamentJointNormalization
import ECRuntimeMOCO.CauchyTournamentStrictOrdering
import ECRuntime.Transition

/-!
C2-B3, source-faithful selection-kernel mathematical pass A: sample
independent q-distinct self-excluding opponents using the audited joint
mass, compute published wins-first/fitness-second comparisons, then rank
contestants with an EXPLICIT index-based final tie resolution. The source
omits the final all-equal tie policy: the index rule is an explicit modeling
choice, not a claim about the published implementation.

Pass B: construct the survivor-set pushforward of the actual finite joint
draw law; show normalized mass using exact finite sum reindexing. Proving
that the selected set has k members and resolving source fitness orientation
remain separate genuine obligations.
-/
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Number of competitors strictly preceding a given competitor by
published wins/fitness score, then index for exact ties. -/
noncomputable def epTournamentRank {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a : Fin N) : Nat :=
  (Finset.univ.filter (fun b : Fin N =>
    epTournamentOutranks fitness draw b a ∨
    (epTournamentWinCount fitness (draw b) b =
      epTournamentWinCount fitness (draw a) a ∧
      fitness b = fitness a ∧ b.val < a.val))).card

/-- Survivors selected by the actual tournament score: choose ranks
strictly below k, using stable contestant index only for full score ties. -/
noncomputable def epTournamentTopK (k : Nat)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun a => epTournamentRank fitness draw a < k)

/-- Push the genuine finite product draw distribution forward through
wins-first/fitness-second survivor ranking. -/
noncomputable def epTournamentSurvivorMass (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k))) : Real :=
  ∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
    if epTournamentTopK k fitness draw = survivors then
      epTournamentJointOpponentWeight k q draw else 0

/-- The complete (not restricted-to-legal) tournament survivor pushforward
is a probability law, provided the actual legal draw space is nonempty.
There is no elitist substitution or assumed survivor mutation mechanism. -/
theorem epTournamentSurvivorMass_normalized (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q) :
    (∑ survivors : Finset (Fin (2 * k)),
      epTournamentSurvivorMass k q fitness survivors) = 1 := by
  classical
  calc
    (∑ survivors : Finset (Fin (2 * k)),
        epTournamentSurvivorMass k q fitness survivors) =
      ∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
        epTournamentJointOpponentWeight k q draw := by
          change (∑ survivors : Finset (Fin (2 * k)),
              ECRuntime.pushforwardWeight
                (epTournamentJointOpponentWeight k q)
                (epTournamentTopK k fitness) survivors) = _
          exact ECRuntime.pushforwardWeight_sum _ _
    _ = 1 := epTournamentJointOpponentWeight_normalized k q hadmissible

end ECRuntimeMOCO
