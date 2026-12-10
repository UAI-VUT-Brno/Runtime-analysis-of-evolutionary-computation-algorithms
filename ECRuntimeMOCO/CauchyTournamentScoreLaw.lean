import ECRuntimeMOCO.CauchySingleOffspringMeasurableSelector
import Mathlib.Data.Finset.Card

/-!
# C2 B3: actual EP tournament win counts and fitness tie-breaking

Source algorithm (Zhang--Hu 2015, Algorithm 1, Step 5): each of 2k
parents/offspring faces q DISTINCT uniformly selected opponents. A win
is awarded when the competitor has greater fitness; select the k largest
win scores, resolving equal scores by greater fitness. This deterministic
score calculation is the indispensable core of the source selector, not
the previously verified one-offspring elitist model.

Source discrepancy: the paper also says its objective is MINIMIZED, but
Step 5 describes winning by GREATER fitness. Do not silently reverse
this ordering; resolve whether 'fitness' is a transformed maximization
score before claiming the original EP transition law.

Pass B: Finset enforces distinct opponent indices. The subsequent kernel
must sample *self-excluding* q-subsets and implement the top-k score order
with a specified residual tie policy; neither is assumed here.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Number of tournament wins against a finite set of distinct opponents,
with the paper's stated strictly-greater-fitness comparison. -/
noncomputable def epTournamentWinCount {N : Nat}
    (fitness : Fin N → Real) (opponents : Finset (Fin N))
    (competitor : Fin N) : Nat :=
  (opponents.filter (fun other => fitness other < fitness competitor)).card

/-- A tournament score is monotone in the candidate's fitness when the
same opponent draw is used, including all strict-comparison ties. -/
theorem epTournamentWinCount_mono_fitness {N : Nat}
    (fitness : Fin N → Real) (opponents : Finset (Fin N))
    (a b : Fin N) (hab : fitness a ≤ fitness b) :
    epTournamentWinCount fitness opponents a ≤
      epTournamentWinCount fitness opponents b := by
  unfold epTournamentWinCount
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hmem, hlt⟩
  exact Finset.mem_filter.mpr ⟨hmem, lt_of_lt_of_le hlt hab⟩

/-- The source's score ordering: higher wins, and on equal wins higher
fitness. Further all-equal ties require an explicit policy. -/
def epTournamentOutranks {N : Nat}
    (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a b : Fin N) : Prop :=
  epTournamentWinCount fitness (opponents a) a >
      epTournamentWinCount fitness (opponents b) b ∨
    (epTournamentWinCount fitness (opponents a) a =
      epTournamentWinCount fitness (opponents b) b ∧
      fitness a > fitness b)

/-- Under equal win counts, the paper's explicit fitness tie-breaker
puts the strictly fitter individual above the other. -/
theorem epTournamentOutranks_of_equal_wins {N : Nat}
    (fitness : Fin N → Real)
    (opponents : Fin N → Finset (Fin N)) (a b : Fin N)
    (hwins : epTournamentWinCount fitness (opponents a) a =
      epTournamentWinCount fitness (opponents b) b)
    (hfit : fitness b < fitness a) :
    epTournamentOutranks fitness opponents a b := by
  exact Or.inr ⟨hwins, hfit⟩

end ECRuntimeMOCO
