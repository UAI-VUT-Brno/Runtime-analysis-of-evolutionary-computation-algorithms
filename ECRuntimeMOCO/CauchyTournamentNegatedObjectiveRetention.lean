import ECRuntimeMOCO.CauchyTournamentMinimizationCounterexample

/-!
# C2-B3ac — explicit minimization-compatible score convention

Pass A. The source tournament selects larger *fitness*.  The source's
optimization problem, however, is minimization of an objective f.  The
Proof114-certified counterexample refutes the automatic identification
of numerical fitness with objective f.  A clearly distinguished corrected
variant can instead pass -f as the fitness score.  For a unique strict
minimizer a of f, -f(a) is the strict maximum, and the certified TRUE
randomized q-opponent tournament always includes a among k>0 survivors.

This is a necessary operator-specific orientation bridge, not a claim that
the 2015 paper explicitly used negation, not a full CEP/FEP kernel, and not
proof of absorption of a whole epsilon-optimal population without strict
uniqueness.  The source model discrepancy remains OPEN until the original
fitness convention is reconciled.

Pass B. Reuse the already audited full joint tournament PMF and its
strict-maximal contestant support theorem.  No new sampling model or
assumed deterministic elitism.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Under the *explicitly corrected* minimization score `fitness=-objective`,
any genuine randomized source-style tournament outcome omitting a unique
strict minimizer has probability zero.  This must not be attributed to the
original numerical-fitness convention without correcting its direction. -/
theorem epTournamentNegatedObjective_no_missing_unique_minimizer
    (k q : Nat) (hk : 0 < k)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (objective : Fin (2 * k) → Real)
    (a : Fin (2 * k))
    (hmin : ∀ b, b ≠ a → objective a < objective b)
    (survivors : Finset (Fin (2 * k)))
    (hmissing : a ∉ survivors) :
    epTournamentSurvivorKernel k q hadmissible (fun i => -objective i)
      {survivors} = 0 := by
  classical
  have hbest : ∀ b, b ≠ a →
      (-objective b) < (-objective a) := by
    intro b hb
    exact neg_lt_neg (hmin b hb)
  rw [epTournamentSurvivorKernel_apply]
  rw [PMF.toMeasure_apply_singleton _ survivors (by trivial)]
  exact epTournamentSurvivorPMF_zero_of_missing_strictBest
    k q hk (fun i => -objective i) hadmissible a hbest survivors hmissing

end ECRuntimeMOCO
