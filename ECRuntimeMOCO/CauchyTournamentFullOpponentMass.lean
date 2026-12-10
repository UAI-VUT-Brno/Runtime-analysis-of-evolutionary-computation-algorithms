import ECRuntimeMOCO.CauchyTournamentUniformOpponentMass

/-!
C2 B3, Pass A. Turn the certified normalized q-distinct opponent-set
mass into a probability mass over the ENTIRE finite draw space. The
support condition is essential: the published selection samples q
opponents without replacement and excludes the focal contestant. The
result is needed before constructing the joint opponent sampling kernel
and measurable top-k survivor map; it is not a substitute for either.

Pass B. Reuse the certified support normalization and Mathlib Finset.sum_subset,
with an exact zero outside the legal support.
-/
namespace ECRuntimeMOCO

/-- A legal nonempty q-opponent set supports a normalized distribution on
ALL q-candidate subsets, giving zero weight to illegal draws. -/
theorem epTournamentOpponentUniformWeight_sum_univ
    (k q : Nat) (a : Fin (2 * k))
    (hlegal : (epTournamentLegalOpponentSets k q a).Nonempty) :
    (∑ s : Finset (Fin (2 * k)),
      epTournamentOpponentUniformWeight k q a s) = 1 := by
  classical
  have hsum :
      (∑ s ∈ epTournamentLegalOpponentSets k q a,
        epTournamentOpponentUniformWeight k q a s) =
      (∑ s : Finset (Fin (2 * k)),
        epTournamentOpponentUniformWeight k q a s) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s hs hslegal
    simp [epTournamentOpponentUniformWeight, hslegal]
  exact hsum.symm.trans
    (epTournamentOpponentUniformWeight_normalized k q a hlegal)

end ECRuntimeMOCO
