import ECRuntimeMOCO.CauchyTournamentMeasurableComparison
import ECRuntimeMOCO.CauchyTournamentSurvivorPushforward

/-!
# C2-B3x — measurability of actual tournament survivor membership

Mathematical pass. Once the genuine wins/fitness/index comparison for a
fixed complete opponent draw is Borel, its finite count of strictly earlier
competitors is Borel, even at all equality/tie boundaries. Selection among
the top `k` is the sublevel event of this measurable count. Thus membership
of ANY contestant in the deterministic survivor set is a measurable event
in the real-valued fitness vector. This is precisely the missing comparison-
to-selection bridge for the original finite-tournament randomization.

The theorem leaves the published tie ambiguity explicit: index resolution is
our stated model completion, not a verified source assumption. A complete
population transition also requires continuous offspring mutation, the
source fitness orientation, and sampling of joint tournament opponents.

Lean pass. Induct on the finite set of opponents using the certified
`epTournamentIndexOutranks_measurableSet`; reuse `Measurable.ite` and
Mathlib's `measurableSet_lt`. No new axiom or fictitious independence.
-/

namespace ECRuntimeMOCO

/-- The actual integer rank of a specified contestant is measurable in all
real fitness scores when the opponent draw is fixed. -/
theorem epTournamentRank_measurable {N : Nat}
    (draw : Fin N -> Finset (Fin N)) (a : Fin N) :
    Measurable (fun fitness : Fin N -> Real =>
      epTournamentRank fitness draw a) := by
  classical
  have hcount (s : Finset (Fin N)) :
      Measurable (fun fitness : Fin N -> Real =>
        (s.filter (fun b => epTournamentIndexOutranks fitness draw b a)).card) := by
    induction s using Finset.induction_on with
    | empty =>
        change Measurable (fun _ : Fin N -> Real => (0 : Nat))
        exact measurable_const
    | @insert b s hb ih =>
        have hset : MeasurableSet
            {fitness : Fin N -> Real | epTournamentIndexOutranks fitness draw b a} :=
          epTournamentIndexOutranks_measurableSet draw b a
        have heq :
            (fun fitness : Fin N -> Real =>
              ((insert b s).filter
                (fun c => epTournamentIndexOutranks fitness draw c a)).card) =
            (fun fitness : Fin N -> Real =>
              if epTournamentIndexOutranks fitness draw b a then
                (s.filter (fun c => epTournamentIndexOutranks fitness draw c a)).card + 1
              else (s.filter (fun c => epTournamentIndexOutranks fitness draw c a)).card) := by
          funext fitness
          by_cases h : epTournamentIndexOutranks fitness draw b a
          · simp [Finset.filter_insert, h, hb]
          · simp [Finset.filter_insert, h]
        rw [heq]
        exact Measurable.ite hset (ih.add_const 1) ih
  -- The ranking definition is a filter of the fully tie-completed order.
  -- Unlike `change`, the explicit definitional reductions also unfold the
  -- final index-tie predicate in the rank's stored Finset filter.
  simpa only [epTournamentRank, epTournamentIndexOutranks] using
    (hcount Finset.univ)

/-- Every contestant's membership in the actual wins/fitness/index top-k
survivor set is a Borel event, for every fixed joint opponent draw. -/
theorem epTournamentTopK_mem_measurableSet (k : Nat)
    (draw : Fin (2 * k) -> Finset (Fin (2 * k)))
    (a : Fin (2 * k)) :
    MeasurableSet {fitness : Fin (2 * k) -> Real |
      a ∈ epTournamentTopK k fitness draw} := by
  classical
  have hevent :
      {fitness : Fin (2 * k) → Real |
        a ∈ epTournamentTopK k fitness draw} =
      {fitness : Fin (2 * k) → Real |
        epTournamentRank fitness draw a < k} := by
    ext fitness
    simp only [Set.mem_setOf_eq, epTournamentTopK, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hevent]
  exact measurableSet_lt (epTournamentRank_measurable draw a)
    (measurable_const : Measurable (fun _ : Fin (2 * k) → Real => k))

end ECRuntimeMOCO
