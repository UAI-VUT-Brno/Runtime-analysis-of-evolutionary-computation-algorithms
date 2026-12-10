import ECRuntimeMOCO.CauchyTournamentTopKExactCard
import ECRuntimeMOCO.CauchyTournamentSurvivorNonnegative

/-!
# C2-B3 -- true opponent-randomized tournament preserves population size

Pass A: The certified rank-threshold theorem chooses exactly k survivor
indices for *each* admissible opponent draw.  Pushing the independently
certified joint draw distribution through this deterministic ranking must
therefore assign zero mass to every survivor set of another size.  This is
an event-level support theorem for the actual randomized selection law,
not a deterministic elitist approximation.  It does not identify the
paper's unspecified complete-tie policy or implement continuous mutation.
-/
namespace ECRuntimeMOCO

/-- The genuine randomized opponent-selection pushforward never puts
positive probability on a survivor population whose size differs from k. -/
theorem epTournamentSurvivorMass_zero_of_card_ne (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k)))
    (hcard : survivors.card ≠ k) :
    epTournamentSurvivorMass k q fitness survivors = 0 := by
  classical
  unfold epTournamentSurvivorMass
  apply Finset.sum_eq_zero
  intro draw _
  have hne : epTournamentTopK k fitness draw ≠ survivors := by
    intro heq
    exact hcard ((congrArg Finset.card heq).symm.trans
      (epTournamentTopK_card_eq k fitness draw))
  simp [hne]

end ECRuntimeMOCO
