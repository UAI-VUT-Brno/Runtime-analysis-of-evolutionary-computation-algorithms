import ECRuntimeMOCO.CauchyTournamentSurvivorLaw

/-!
# C2-B3: source tournament selection is invariant under fitness rescaling

Pass A. The published tournament compares fitness using strict inequalities
and uses its value only for ordering tied win-count contestants. Therefore
any strictly increasing fitness transformation preserves every sampled
contestant's wins, the complete tie rule, its rank, its exact survivor set,
and its full randomized survivor PMF. The result validates an important
part of the source's fitness/score convention: *increasing* rescalings are
harmless; a *decreasing* minimization-to-maximization conversion is NOT
covered, and would reverse the source's strict comparison. The original
continuous mutation-selection kernel is still open.

Pass B. Reuse the certified finite draw weight, exact ranked top-k, and
normalized survivor PMF. No new postulated transition kernel. Unverified.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The exact wins of a fixed opponent draw depend only on the strict
fitness ordering, not on magnitudes of the real-valued fitness scores. -/
theorem epTournamentWinCount_strictMono {N : Nat}
    (fitness : Fin N → Real) (opponents : Finset (Fin N))
    (a : Fin N) (g : Real → Real) (hg : StrictMono g) :
    epTournamentWinCount (g ∘ fitness) opponents a =
      epTournamentWinCount fitness opponents a := by
  unfold epTournamentWinCount
  apply congrArg Finset.card
  ext other
  simp only [Finset.mem_filter, Function.comp_apply]
  constructor
  · intro h
    exact ⟨h.1, (hg.lt_iff_lt).mp h.2⟩
  · intro h
    exact ⟨h.1, hg h.2⟩

/-- The sampled complete tournament order is unchanged by a strictly
increasing transformation, including the explicit final index tie rule. -/
theorem epTournamentIndexOutranks_strictMono {N : Nat}
    (fitness : Fin N → Real)
    (draw : Fin N → Finset (Fin N)) (a b : Fin N)
    (g : Real → Real) (hg : StrictMono g) :
    epTournamentIndexOutranks (g ∘ fitness) draw a b ↔
      epTournamentIndexOutranks fitness draw a b := by
  unfold epTournamentIndexOutranks epTournamentOutranks
  simp only [epTournamentWinCount_strictMono fitness (draw a) a g hg,
    epTournamentWinCount_strictMono fitness (draw b) b g hg,
    Function.comp_apply, hg.lt_iff_lt, hg.injective.eq_iff]

/-- Ranked survivor positions are identical for any strictly increasing
fitness rescaling, even with complete score ties. -/
theorem epTournamentTopK_strictMono (k : Nat)
    (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (g : Real → Real) (hg : StrictMono g) :
    epTournamentTopK k (g ∘ fitness) draw =
      epTournamentTopK k fitness draw := by
  classical
  unfold epTournamentTopK
  apply Finset.filter_congr
  intro a _
  -- Do not unfold `epTournamentRank` in the outer goal: its definition
  -- expands the index-completed comparison in a way that `change` cannot
  -- reverse.  Prove equality of the two ranks first, then rewrite.
  have hrank : epTournamentRank (g ∘ fitness) draw a =
      epTournamentRank fitness draw a := by
    unfold epTournamentRank
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro b _
    exact epTournamentIndexOutranks_strictMono fitness draw b a g hg
  rw [hrank]

/-- Hence the *entire genuine randomized tournament survivor PMF* is
invariant under strictly increasing reparametrization of the source score. -/
theorem epTournamentSurvivorPMF_strictMono (k q : Nat)
    (fitness : Fin (2 * k) → Real)
    (hadmissible : epTournamentSamplingAdmissible k q)
    (g : Real → Real) (hg : StrictMono g) :
    epTournamentSurvivorPMF k q (g ∘ fitness) hadmissible =
      epTournamentSurvivorPMF k q fitness hadmissible := by
  apply PMF.ext
  intro survivors
  rw [epTournamentSurvivorPMF_apply, epTournamentSurvivorPMF_apply]
  congr 1
  unfold epTournamentSurvivorMass
  apply Finset.sum_congr rfl
  intro draw _
  rw [epTournamentTopK_strictMono k fitness draw g hg]

end ECRuntimeMOCO
