import ECRuntimeMOCO.CauchySourceSelectedTaggedIndividuals
import ECRuntimeMOCO.CauchyTournamentTopKExactCard

/-!
C2-B4d / Pass A: the fixed-scale CEP/FEP source returns exactly k
INDIVIDUALS, not k distinct positions in Euclidean space. Even identical
coordinates from different contestants do not reduce population size.
Establish the exact cardinality identity for the genuine index-tagged output
and the k-survivor tournament, keeping this source invariant explicit for
the pending *joint offspring-survivor* probability kernel.  This does not
assume epsilon-optimal absorption or independence of tournament draws.

Pass B: reuse certified identity-tag injectivity and the certified exact
tournament top-k theorem. Candidate unverified until HPC gates.
-/

namespace ECRuntimeMOCO

/-- Tagging survivors with their genuine genotype preserves the number of
individuals, even if some genotypes have identical real coordinates. -/
theorem epSourceSelectedTaggedIndividuals_card (k d : Nat)
    (parents offspring : Fin k → RealPoint d)
    (survivors : Finset (Fin (2 * k))) :
    (epSourceSelectedTaggedIndividuals k d parents offspring survivors).card =
      survivors.card := by
  classical
  unfold epSourceSelectedTaggedIndividuals
  exact Finset.card_image_iff.mpr (by
    intro i _ j _ hij
    exact epSourceSelectedTaggedIndividuals_injective k d parents offspring hij)

/-- For the REAL q-opponent top-k tournament, a selected tagged population
always contains exactly k individuals, including all tie configurations. -/
theorem epSourceTournamentTaggedPopulation_card (k d : Nat)
    (parents offspring : Fin k → RealPoint d)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k))) :
    (epSourceSelectedTaggedIndividuals k d parents offspring
        (epTournamentTopK k fitness draw)).card = k := by
  rw [epSourceSelectedTaggedIndividuals_card]
  exact epTournamentTopK_card_eq k fitness draw

end ECRuntimeMOCO
