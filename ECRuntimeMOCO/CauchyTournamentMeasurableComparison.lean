import ECRuntimeMOCO.CauchyTournamentMeasurableWins
import ECRuntimeMOCO.CauchyTournamentCompleteTieOrder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# C2-B3w — measurable source win/fitness/index comparisons

Mathematical pass A. For each *fixed* opponent draw and pair of contestant
indices, source Algorithm 1 compares two finite integer win counts, then
real fitness, then our explicitly declared residual index tiebreak. The
wins are Borel functions of the entire fitness vector (B3v). Strict order
and equality are Borel relations on these measurable functions. A fixed
index comparison is a constant proposition; consequently the complete
ranking relation is a measurable event in fitness-vector space. This is a
necessary step to proving that top-k survivor selection, and ultimately
the randomized tournament law, is a measurable kernel. It does not resolve
the source minimization/greater-fitness discrepancy.

Pass B. Reuse the original actual win-count proof, Mathlib measurableSet_lt
and measurableSet_eq_fun, and finite unions/intersections. Proof106
failed on nonexistent Set.ofPred simplification constants; Proof107 uses a
set-extensionality equality for the index tie event. Statement unchanged;
HPC recheck pending.
-/

namespace ECRuntimeMOCO

/-- For each legal or nonlegal *fixed* opponent draw, a specified contestant
outranking another is a Borel event in the full real fitness vector. -/
theorem epTournamentIndexOutranks_measurableSet {N : Nat}
    (draw : Fin N → Finset (Fin N)) (a b : Fin N) :
    MeasurableSet {fitness : Fin N → Real |
      epTournamentIndexOutranks fitness draw a b} := by
  classical
  have ha : Measurable (fun fitness : Fin N → Real =>
      epTournamentWinCount fitness (draw a) a) :=
    epTournamentWinCount_measurable (draw a) a
  have hb : Measurable (fun fitness : Fin N → Real =>
      epTournamentWinCount fitness (draw b) b) :=
    epTournamentWinCount_measurable (draw b) b
  have hfa : Measurable (fun fitness : Fin N → Real => fitness a) :=
    measurable_pi_apply a
  have hfb : Measurable (fun fitness : Fin N → Real => fitness b) :=
    measurable_pi_apply b
  have hstrict : MeasurableSet {fitness : Fin N → Real |
      epTournamentWinCount fitness (draw b) b <
        epTournamentWinCount fitness (draw a) a} :=
    measurableSet_lt hb ha
  have hwinEq : MeasurableSet {fitness : Fin N → Real |
      epTournamentWinCount fitness (draw a) a =
        epTournamentWinCount fitness (draw b) b} :=
    measurableSet_eq_fun ha hb
  have hfit : MeasurableSet {fitness : Fin N → Real |
      fitness b < fitness a} := measurableSet_lt hfb hfa
  have hfitEq : MeasurableSet {fitness : Fin N → Real |
      fitness a = fitness b} := measurableSet_eq_fun hfa hfb
  have hsource : MeasurableSet {fitness : Fin N → Real |
      epTournamentOutranks fitness draw a b} := by
    change MeasurableSet
      ({fitness : Fin N → Real |
        epTournamentWinCount fitness (draw b) b <
          epTournamentWinCount fitness (draw a) a} ∪
       ({fitness : Fin N → Real |
        epTournamentWinCount fitness (draw a) a =
          epTournamentWinCount fitness (draw b) b} ∩
        {fitness : Fin N → Real | fitness b < fitness a}))
    exact hstrict.union (hwinEq.inter hfit)
  have hindex : MeasurableSet {fitness : Fin N → Real |
      epTournamentWinCount fitness (draw a) a =
        epTournamentWinCount fitness (draw b) b ∧
      fitness a = fitness b ∧ a.val < b.val} := by
    by_cases hidx : a.val < b.val
    · have hevents :
          {fitness : Fin N → Real |
            epTournamentWinCount fitness (draw a) a =
              epTournamentWinCount fitness (draw b) b ∧
            fitness a = fitness b ∧ a.val < b.val} =
          {fitness : Fin N → Real |
            epTournamentWinCount fitness (draw a) a =
              epTournamentWinCount fitness (draw b) b} ∩
          {fitness : Fin N → Real | fitness a = fitness b} := by
        ext fitness
        simp [hidx]
      rw [hevents]
      exact hwinEq.inter hfitEq
    · have hempty :
          {fitness : Fin N → Real |
            epTournamentWinCount fitness (draw a) a =
              epTournamentWinCount fitness (draw b) b ∧
            fitness a = fitness b ∧ a.val < b.val} = ∅ := by
        ext fitness
        simp [hidx]
      rw [hempty]
      exact MeasurableSet.empty
  change MeasurableSet
    ({fitness : Fin N → Real | epTournamentOutranks fitness draw a b} ∪
     {fitness : Fin N → Real |
       epTournamentWinCount fitness (draw a) a =
         epTournamentWinCount fitness (draw b) b ∧
       fitness a = fitness b ∧ a.val < b.val})
  exact hsource.union hindex

end ECRuntimeMOCO
