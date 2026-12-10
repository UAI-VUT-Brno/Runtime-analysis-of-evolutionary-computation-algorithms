import ECRuntimeMOCO.CauchyTournamentSurvivorKernel
import ECRuntimeMOCO.CauchyTournamentStrictBestLaw

/-!
# C2-B3ab — source optimization-direction counterexample for true EP selection

Pass A. Section 2.2 of Zhang--Hu (2015) specifies *minimization*, while
Section 2.1 awards each tournament win to the contestant of *higher*
fitness and then selects the highest win count with higher fitness as tie
break. With a single survivor (k=1), two contestants of distinct fitness,
and genuine q-opponent sampling, the unique numeric MAXIMUM must survive.
The unique numeric MINIMUM therefore has ZERO probability of surviving.
This contradicts unconditional absorption of the original minimization
optimal set as asserted in the paper's Lemma 9, unless fitness is explicitly
negated or a different winner direction is used. It is an actual two-
contestant source-tournament counterexample, NOT an abstract selection proxy.

Pass B. Use certified strict-maximum support of the *full randomized joint*
opponent PMF and the Proof113 certified measurable survivor Markov kernel;
prove the Fin 2 strict-maximum condition by exhaustive finite cases.
This formalizes the mathematical obstruction; it does not establish
source-paper CEP/FEP convergence or a full continuous mutation kernel.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Under the published higher-fitness-wins tournament, if there are
exactly two contestants and one survivor, a uniquely smallest fitness
contestant cannot be selected. An optimum for the paper's minimization
problem is therefore not generally retained. -/
theorem epTournament_minimizer_lost_two_contestants
    (q : Nat) (hadmissible : epTournamentSamplingAdmissible 1 q)
    (fitness : Fin 2 → Real)
    (hmin : fitness 0 < fitness 1) :
    epTournamentSurvivorKernel 1 q hadmissible fitness
      {({0} : Finset (Fin 2))} = 0 := by
  classical
  have hbest : ∀ b : Fin 2, b ≠ (1 : Fin 2) → fitness b < fitness 1 := by
    intro b hne
    fin_cases b
    · simpa using hmin
    · exact False.elim (hne rfl)
  have hmissing : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [epTournamentSurvivorKernel_apply]
  rw [PMF.toMeasure_apply_singleton _ _ (by trivial)]
  exact epTournamentSurvivorPMF_zero_of_missing_strictBest
    1 q (by decide) fitness hadmissible 1 hbest {0} hmissing

end ECRuntimeMOCO
