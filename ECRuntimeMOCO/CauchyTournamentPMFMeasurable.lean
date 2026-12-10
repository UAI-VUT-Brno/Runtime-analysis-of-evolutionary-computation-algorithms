import ECRuntimeMOCO.CauchyTournamentSurvivorMassMeasurable
import ECRuntimeMOCO.CauchyTournamentSurvivorLaw

/-!
# C2-B3z — genuine random tournament law has measurable singleton masses

Pass A. The original source-style tournament samples the complete vector
of q distinct self-excluding opponent sets, computes the wins/fitness
ranking and chooses the best k contestants. Its fixed-fitness survivor
PMF has already been certified as normalized. After proving measurable
fitness dependence of the full joint-draw pushforward (B3y), its ENNReal
singleton masses are measurable. This is a crucial Markov-kernel interface
for composing the source tournament with continuous population mutation;
it is NOT an independent-winner model or an elitist surrogate.

The unspecified complete-tie resolution (currently index order), fitness
orientation, and source Gaussian/Cauchy population mutation remain explicit.
Pass B reuses the original PMF and Mathlib `ENNReal.measurable_ofReal`.
-/

namespace ECRuntimeMOCO

/-- Measurability of every singleton probability of the actual randomized
joint-opponent tournament survivor distribution in its whole fitness input. -/
theorem epTournamentSurvivorPMF_mass_measurable (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k))) :
    Measurable (fun fitness : Fin (2 * k) → Real =>
      epTournamentSurvivorPMF k q fitness hadmissible survivors) := by
  change Measurable (fun fitness : Fin (2 * k) → Real =>
    ENNReal.ofReal (epTournamentSurvivorMass k q fitness survivors))
  exact ENNReal.measurable_ofReal.comp
    (epTournamentSurvivorMass_measurable k q survivors)

end ECRuntimeMOCO
