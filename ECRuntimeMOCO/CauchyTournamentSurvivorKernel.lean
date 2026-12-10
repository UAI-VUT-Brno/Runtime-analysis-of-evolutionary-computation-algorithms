import ECRuntimeMOCO.CauchyTournamentPMFMeasurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic

/-!
# C2-B3aa — actual randomized opponent tournament as a measurable Markov kernel

Pass A. The source-style q-opponent law is already certified as a genuine
normalized PMF on k-element survivor index sets, and Proof110 certifies its
singleton masses as Borel functions of the complete real fitness vector.
Since the output space is finite, the mass of *any* measurable survivor event
is the finite sum of those singleton masses. This proves measurability into
`Measure` via Mathlib's Giry-monad criterion and gives a Markov kernel from
fitness vectors to survivor index sets. It uses the complete joint opponent
law, never independent marginal winners. The published continuous mutation,
fitness direction, and unspecified final tie policy remain separate.

Pass B. Reuse the exact normalized PMF and its audited mass-measurability
lemma, `PMF.toMeasure_apply`, `Measure.measurable_of_measurable_coe` and
finite-sum measurability. No additional probabilistic assumptions.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Survivor index sets form a finite discrete measurable space. This is
not a measurable structure on continuous genotypes or on fitness itself. -/
instance instEPTournamentSurvivorMeasurableSpace (k : Nat) :
    MeasurableSpace (Finset (Fin (2 * k))) := ⊤

/-- The *actual* joint-opponent survivor distribution is a measurable
Markov kernel in the real fitness vector. -/
noncomputable def epTournamentSurvivorKernel (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q) :
    Kernel (Fin (2 * k) → Real) (Finset (Fin (2 * k))) := by
  classical
  refine ⟨(fun fitness =>
    (epTournamentSurvivorPMF k q fitness hadmissible).toMeasure), ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hsum : Measurable (fun fitness : Fin (2 * k) → Real =>
      ∑ survivors : Finset (Fin (2 * k)),
        s.indicator (fun a => epTournamentSurvivorPMF k q fitness hadmissible a)
          survivors) := by
    apply Finset.measurable_sum
    intro survivors _
    by_cases hmem : survivors ∈ s
    · simpa only [Set.indicator_of_mem hmem] using
        epTournamentSurvivorPMF_mass_measurable k q hadmissible survivors
    · simpa only [Set.indicator_of_notMem hmem] using
        (measurable_const : Measurable (fun _ : Fin (2 * k) → Real => (0 : ENNReal)))
  have heq : (fun fitness : Fin (2 * k) → Real =>
        (epTournamentSurvivorPMF k q fitness hadmissible).toMeasure s) =
      (fun fitness : Fin (2 * k) → Real =>
        ∑ survivors : Finset (Fin (2 * k)),
          s.indicator (fun a => epTournamentSurvivorPMF k q fitness hadmissible a)
            survivors) := by
    funext fitness
    rw [PMF.toMeasure_apply
      (epTournamentSurvivorPMF k q fitness hadmissible) hs]
    simp only [tsum_fintype]
  rw [heq]
  exact hsum

@[simp] theorem epTournamentSurvivorKernel_apply (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (fitness : Fin (2 * k) → Real) :
    epTournamentSurvivorKernel k q hadmissible fitness =
      (epTournamentSurvivorPMF k q fitness hadmissible).toMeasure := rfl

/-- Normalization is inherited from the genuine source tournament PMF. -/
instance instIsMarkovKernelEPTournamentSurvivorKernel (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q) :
    IsMarkovKernel (epTournamentSurvivorKernel k q hadmissible) :=
  ⟨fun fitness => by
    change IsProbabilityMeasure
      ((epTournamentSurvivorPMF k q fitness hadmissible).toMeasure)
    infer_instance⟩

/-- Singleton kernel masses recover the certified joint opponent law. -/
theorem epTournamentSurvivorKernel_singleton (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (fitness : Fin (2 * k) → Real)
    (survivors : Finset (Fin (2 * k))) :
    epTournamentSurvivorKernel k q hadmissible fitness {survivors} =
      ENNReal.ofReal (epTournamentSurvivorMass k q fitness survivors) := by
  rw [epTournamentSurvivorKernel_apply]
  rw [PMF.toMeasure_apply_singleton _ survivors (by trivial)]
  exact epTournamentSurvivorPMF_apply k q fitness hadmissible survivors

end ECRuntimeMOCO
