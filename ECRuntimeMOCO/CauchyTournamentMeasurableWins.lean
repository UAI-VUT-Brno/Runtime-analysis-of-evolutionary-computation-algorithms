import ECRuntimeMOCO.CauchyTournamentScoreLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# C2-B3v — measurable actual tournament win counts

Pass A: Step 5 of the published EP algorithm counts the opponents whose
real-valued reported fitness is strictly smaller. For every *fixed legal
opponent draw*, every pairwise comparison is Borel measurable (including
ties). The integer win count is therefore measurable by induction over the
finite opponent set. This is the missing analytic bridge from finite
combinatorics to a measurable tournament kernel. It does not pretend that
the selected survivors or the entire mutation-selection population kernel
are yet measurable, and it does not settle the source's fitness orientation.

Pass B: `measurable_pi_apply`, `measurableSet_lt`, and measurability of a
piecewise finite addition. No replacement with an elitist selector.
HPC-unverified.
-/

namespace ECRuntimeMOCO

/-- Under a fixed opponent sample, the actual integer number of tournament
wins is a measurable function of the full vector of real fitness scores. -/
theorem epTournamentWinCount_measurable {N : Nat}
    (opponents : Finset (Fin N)) (a : Fin N) :
    Measurable (fun fitness : Fin N → Real =>
      epTournamentWinCount fitness opponents a) := by
  classical
  induction opponents using Finset.induction_on with
  | empty =>
      change Measurable (fun _ : Fin N → Real => (0 : Nat))
      exact measurable_const
  | @insert b s hb ih =>
      have hlt : MeasurableSet
          {fitness : Fin N → Real | fitness b < fitness a} :=
        measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)
      have heq :
          (fun fitness : Fin N → Real =>
            epTournamentWinCount fitness (insert b s) a) =
          (fun fitness : Fin N → Real =>
            if fitness b < fitness a then
              epTournamentWinCount fitness s a + 1
            else epTournamentWinCount fitness s a) := by
        funext fitness
        by_cases h : fitness b < fitness a
        · simp [epTournamentWinCount, Finset.filter_insert, h, hb]
        · simp [epTournamentWinCount, Finset.filter_insert, h]
      rw [heq]
      exact Measurable.ite hlt (ih.add_const 1) ih

end ECRuntimeMOCO
