import ECRuntimeMOCO.CauchyTournamentMeasurableTopK

/-!
# C2-B3y — measurability of the genuine randomized survivor PMF

Pass A. For any fixed legal or illegal joint opponent draw, the original
wins/fitness/index tournament top-k set has measurable singleton-membership
events (B3x). Equality with an arbitrary fixed survivor set is a FINITE
intersection of such measurable events and their complements. Summing the
actual source-style joint-draw probability weights over those equality
events therefore gives a measurable real-valued *randomized* survivor mass,
with the original exact joint q-distinct opponent law and final index tie
resolution. This is not an elitist replacement.

The remaining source-paper critical obligation is to compose this actual
finite randomized selector with measurable fitness evaluation and genuine
continuous Gaussian/Cauchy population mutation, and check the source's
fitness orientation and residual tie policy. This candidate does not
assert those missing conditions.

Pass B. Reuse B3x, `MeasurableSet.iInter` and Mathlib's finite-sum
measurability. Candidate pending owner HPC.
-/

namespace ECRuntimeMOCO

/-- For each fixed draw and target survivor set, equality of the actual
source-style top-k selection with that set is a Borel event in fitness. -/
theorem epTournamentTopK_eq_measurableSet (k : Nat)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (survivors : Finset (Fin (2 * k))) :
    MeasurableSet {fitness : Fin (2 * k) → Real |
      epTournamentTopK k fitness draw = survivors} := by
  classical
  have hpart (a : Fin (2 * k)) :
      MeasurableSet {fitness : Fin (2 * k) → Real |
        (a ∈ epTournamentTopK k fitness draw) ↔ a ∈ survivors} := by
    by_cases ha : a ∈ survivors
    · simpa only [ha, iff_true] using epTournamentTopK_mem_measurableSet k draw a
    · have hnot : MeasurableSet {fitness : Fin (2 * k) → Real |
          a ∉ epTournamentTopK k fitness draw} := by
        change MeasurableSet
          ({fitness : Fin (2 * k) → Real |
            a ∈ epTournamentTopK k fitness draw}ᶜ)
        exact (epTournamentTopK_mem_measurableSet k draw a).compl
      simpa only [ha, iff_false] using hnot
  have hall : MeasurableSet (⋂ a : Fin (2 * k),
      {fitness : Fin (2 * k) → Real |
        (a ∈ epTournamentTopK k fitness draw) ↔ a ∈ survivors}) :=
    MeasurableSet.iInter hpart
  have hevents :
      {fitness : Fin (2 * k) → Real |
        epTournamentTopK k fitness draw = survivors} =
      ⋂ a : Fin (2 * k), {fitness : Fin (2 * k) → Real |
        (a ∈ epTournamentTopK k fitness draw) ↔ a ∈ survivors} := by
    ext fitness
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro heq a
      rw [heq]
    · intro hall'
      apply Finset.ext
      intro a
      exact hall' a
  rw [hevents]
  exact hall

/-- The actual finite joint-opponent randomized tournament survivor PMF
is Borel measurable in the full fitness vector, without an independence
assumption on selected survivors or an elitist proxy. -/
theorem epTournamentSurvivorMass_measurable (k q : Nat)
    (survivors : Finset (Fin (2 * k))) :
    Measurable (fun fitness : Fin (2 * k) → Real =>
      epTournamentSurvivorMass k q fitness survivors) := by
  classical
  unfold epTournamentSurvivorMass
  apply Finset.measurable_sum
  intro draw _
  exact Measurable.ite
    (epTournamentTopK_eq_measurableSet k draw survivors)
    measurable_const measurable_const

end ECRuntimeMOCO
