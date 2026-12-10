import ECRuntimeMOCO.CauchyTournamentSurvivorCardSupport
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# C2-B3: genuine tournament randomization as a normalized probability law

Pass A. For a fixed vector of *real* fitness scores, the already audited
joint independent, distinct, self-excluding opponent law is pushed through
the wins-first/fitness-second top-k selection. Proof 96 certified the
nonnegative pushforward, its normalization, and zero mass away from k
survivors. These three facts suffice to package the actual opponent-
randomized survivor distribution as a `PMF`; no deterministic surrogate,
pointwise choice of opponents, or assumption that the best parent survives.

Pass B. Reuse Mathlib `PMF.ofFintype` and `ENNReal.ofReal_sum_of_nonneg`.
The next critical step is measurable dependence on continuous fitness and
offspring, so this *fixed-score probability law* must NOT be mistaken for
the paper's complete population-to-population stochastic transition kernel.
The unmentioned final tie policy is index-based here and must be reconciled.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- A normalized survivor-law PMF for the actual q-opponent randomized
EP tournament, with its explicitly specified residual index tie rule. -/
noncomputable def epTournamentSurvivorPMF (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q) :
    PMF (Finset (Fin (2 * k))) :=
  PMF.ofFintype
    (fun survivors =>
      ENNReal.ofReal (epTournamentSurvivorMass k q fitness survivors)) (by
    have hnonneg : ∀ survivors ∈ (Finset.univ :
        Finset (Finset (Fin (2 * k)))),
        0 ≤ epTournamentSurvivorMass k q fitness survivors := by
      intro survivors _
      exact epTournamentSurvivorMass_nonneg k q fitness survivors
    calc
      (∑ survivors : Finset (Fin (2 * k)),
        ENNReal.ofReal (epTournamentSurvivorMass k q fitness survivors)) =
          ENNReal.ofReal (∑ survivors : Finset (Fin (2 * k)),
            epTournamentSurvivorMass k q fitness survivors) := by
              symm
              exact ENNReal.ofReal_sum_of_nonneg hnonneg
      _ = 1 := by
        rw [epTournamentSurvivorMass_normalized k q fitness hadmissible]
        norm_num)

/-- The finite tournament probability law is precisely the actual
opponent-draw pushforward, not a newly assumed distribution. -/
@[simp] theorem epTournamentSurvivorPMF_apply (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k))) :
    epTournamentSurvivorPMF k q fitness hadmissible survivors =
      ENNReal.ofReal (epTournamentSurvivorMass k q fitness survivors) := by
  rfl

/-- No survivor set of the wrong cardinality has any tournament PMF mass. -/
theorem epTournamentSurvivorPMF_card_support (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (survivors : Finset (Fin (2 * k)))
    (hcard : survivors.card ≠ k) :
    epTournamentSurvivorPMF k q fitness hadmissible survivors = 0 := by
  rw [epTournamentSurvivorPMF_apply]
  rw [epTournamentSurvivorMass_zero_of_card_ne k q fitness survivors hcard]
  simp

end ECRuntimeMOCO
