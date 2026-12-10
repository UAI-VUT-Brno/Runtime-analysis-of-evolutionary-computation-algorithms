import ECRuntimeMOCO.CauchyTournamentSurvivorPushforward
import ECRuntimeMOCO.CauchyTournamentJointOpponentSupport
import ECRuntimeMOCO.CauchyTournamentCompleteTieOrder

/-!
C2-B4g -- a source-specific obstruction to unqualified epsilon-optimal
population absorption in the actual q-distinct-opponent EP tournament.

PASS A: the accepted intended fitness = -objective convention aligns
strictly better objective values with larger tournament fitness. However,
with TWO equally best contestants, neither necessarily scores a win when
each draws the other. Three strictly worse contestants can simultaneously
score against an even worse one. When k=3 and q=1 the full source top-k
ranking then deletes both global optima. Every opponent set below is legal,
so the event is in the support of the genuine joint opponent PMF.

This counterexample is distinct from the already certified unique STRICT
best retention law; it does not change the user-approved sign interpretation.
The paper's absorption and runtime hypotheses must be restricted or repaired.

PASS B: expand the actual certified wins-first, fitness-second, index-tie
ranking on six finitely enumerated contestants; no abstract surrogate
selection rule, no unapproved axiom or admitted obligation.
Owner-HPC compile, frozen theorem types and transitive axioms are required.
-/

namespace ECRuntimeMOCO

/-- Two exact fitness maximizers (indices 0,1) and four worse contestants.
These are maximization-compatible fitness values for a minimization objective. -/
def epTiedOptimumWitnessFitness (i : Fin 6) : Real :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => -1
  | 3 => -2
  | 4 => -3
  | _ => -4

/-- Six explicit legal singleton opponent draws, one per contestant. -/
def epTiedOptimumWitnessDraw (i : Fin 6) : Finset (Fin 6) :=
  match i.val with
  | 0 => {1}
  | 1 => {0}
  | 2 => {5}
  | 3 => {5}
  | 4 => {5}
  | _ => {2}

/-- Each witness sample follows q=1 self-excluding source sampling exactly. -/
theorem epTiedOptimumWitnessDraw_legal :
    ∀ i : Fin 6,
      epTiedOptimumWitnessDraw i ∈ epTournamentLegalOpponentSets 3 1 i := by
  intro i
  fin_cases i <;> decide

/-- The displayed legal joint opponent draw has strictly positive source
probability; the loss below is not a zero-probability bookkeeping artifact. -/
theorem epTiedOptimumWitnessDraw_positive_mass :
    0 < epTournamentJointOpponentWeight 3 1 epTiedOptimumWitnessDraw := by
  classical
  unfold epTournamentJointOpponentWeight
  apply Finset.prod_pos
  intro i _
  have hmem := epTiedOptimumWitnessDraw_legal i
  have hcard : (0 : Real) <
      ((epTournamentLegalOpponentSets 3 1 i).card : Real) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  simp only [epTournamentOpponentUniformWeight, if_pos hmem]
  exact one_div_pos.mpr hcard

/-! Normalize the six contestants' full wins/fitness/index ordering
before counting ranks. This avoids unfolding six symbolic cardinalities in
one large goal and still computes the EXACT published tournament ordering. -/
private def epTiedOptimumWitnessPriority (i : Fin 6) : Nat :=
  match i.val with
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 0 => 3
  | 1 => 4
  | _ => 5

/-- The six *actual* win counts, evaluated BEFORE any comparison of
contestants. In particular only contestants 2, 3 and 4 win their draws.
This prevents `Finset.card` from remaining symbolic in the 36 comparisons. -/
private theorem epTiedOptimumWitness_win_count (i : Fin 6) :
    epTournamentWinCount epTiedOptimumWitnessFitness
      (epTiedOptimumWitnessDraw i) i =
        (if i = (2 : Fin 6) ∨ i = (3 : Fin 6) ∨
            i = (4 : Fin 6) then 1 else 0) := by
  classical
  -- Reduce the singleton Finset filter before applying arithmetic
  -- normalization: norm_num alone does not evaluate the remaining
  -- Finset.filter.card goal (Proof135 HPC failure at line 91).
  -- The remaining cases after singleton opponent-set expansion were
  -- `{x ∈ {5} | fitness x < c}.card = 1` for c = -1,-2,-3.
  -- Normalize the singleton filter before evaluating the real comparison.
  fin_cases i <;>
    simp [epTournamentWinCount, epTiedOptimumWitnessFitness,
      epTiedOptimumWitnessDraw, Finset.filter_singleton] <;>
    norm_num [epTiedOptimumWitnessFitness]

/-- Compare all six contestants by the genuine wins-first/fitness-second/
index-last ordering, using independently calculated genuine win counts.
The priority is only a finite proof certificate, not a replacement ranking. -/
private theorem epTiedOptimumWitness_priority_comparison (a b : Fin 6) :
    epTournamentIndexOutranks epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw a b ↔
    epTiedOptimumWitnessPriority a < epTiedOptimumWitnessPriority b := by
  classical
  -- Explicitly rewrite the already normalized REAL win counts before
  -- enumerating the 36 concrete pairwise rankings. This prevents the
  -- nested if-expressions left unresolved by Proof135 norm_num.
  unfold epTournamentIndexOutranks epTournamentOutranks
  simp only [epTiedOptimumWitness_win_count]
  fin_cases a <;> fin_cases b <;>
    simp [epTiedOptimumWitnessFitness,
      epTiedOptimumWitnessPriority] <;> norm_num

/-- Ranks follow by counting earlier contestants in the verified complete
order. Crucially, the large win-count predicates are no longer symbolic
inside the outer `Finset.card`: they were resolved above pairwise. -/
private theorem epTiedOptimumWitness_rank_values :
    ∀ i : Fin 6,
      epTournamentRank epTiedOptimumWitnessFitness
        epTiedOptimumWitnessDraw i =
        (if i = (2 : Fin 6) then 0 else
         if i = (3 : Fin 6) then 1 else
         if i = (4 : Fin 6) then 2 else
         if i = (0 : Fin 6) then 3 else
         if i = (1 : Fin 6) then 4 else 5) := by
  classical
  intro i
  have hrank :
      epTournamentRank epTiedOptimumWitnessFitness
        epTiedOptimumWitnessDraw i =
      (Finset.univ.filter (fun b : Fin 6 =>
          epTiedOptimumWitnessPriority b <
            epTiedOptimumWitnessPriority i)).card := by
    unfold epTournamentRank
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro b _
    exact epTiedOptimumWitness_priority_comparison b i
  rw [hrank]
  fin_cases i <;> decide

/-- The full wins-first source tournament can discard *both* tied best
contestants, selecting precisely the three less-fit winners instead. -/
theorem epTiedOptimumWitness_selected :
    epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw = ({2, 3, 4} : Finset (Fin 6)) := by
  classical
  ext i
  simp only [epTournamentTopK, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [epTiedOptimumWitness_rank_values i]
  fin_cases i <;> decide

/-- The original tournament does not necessarily retain any exact optimum
under tied best fitness, even after reversing a minimization objective. -/
theorem epTiedOptimumWitness_loses_all_best :
    (0 : Fin 6) ∉ epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw /\
    (1 : Fin 6) ∉ epTournamentTopK 3 epTiedOptimumWitnessFitness
      epTiedOptimumWitnessDraw := by
  rw [epTiedOptimumWitness_selected]
  decide

end ECRuntimeMOCO
