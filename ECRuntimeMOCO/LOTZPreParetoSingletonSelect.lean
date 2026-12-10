import ECRuntimeMOCO.LOTZFirstPhaseOccupiedLevels
import ECRuntimeMOCO.ParetoArchive

/-!
M2-B4, pass A: the published quadratic pre-Pareto phase relies on an
actual SEMO singleton archive at every step until the first canonical LOTZ
point. The missing mathematical fact is that every one-bit neighbor of a
non-Pareto string is LOTZ-comparable with its parent. Here we first prove
the exact *environmental-selection* part: if two objective vectors are
comparable, a singleton archive stays singleton. This is not yet the
one-bit comparability theorem and is not a runtime result.

Pass B: unfold the already verified `semoSelect`, split domination directions,
and reuse the actual `strictDominates` definition. No altered algorithm.
-/
namespace ECRuntimeMOCO

/-- Under genuine LOTZ environmental selection, comparison of the proposed
child to the singleton parent is enough for singleton preservation. -/
theorem lotz_comparable_select_singleton {n : Nat}
    (parent child : ECRuntime.BitString n)
    (hcomp : weakDominates (lotz parent) (lotz child) ∨
       weakDominates (lotz child) (lotz parent)) :
    (semoSelect lotz ({parent} : Finset (ECRuntime.BitString n)) child).card = 1 := by
  classical
  by_cases hold : weakDominates (lotz parent) (lotz child)
  · simp [semoSelect, hold]
  · have hforward : weakDominates (lotz child) (lotz parent) := by
      rcases hcomp with h | h
      · exact False.elim (hold h)
      · exact h
    have hne : lotz child ≠ lotz parent := by
      intro heq
      apply hold
      rw [heq]
      exact ⟨le_refl _, le_refl _⟩
    have hstrict : strictDominates (lotz child) (lotz parent) := ⟨hforward, hne⟩
    have hreject : ¬ ∃ resident ∈ ({parent} : Finset (ECRuntime.BitString n)),
        weakDominates (lotz resident) (lotz child) := by
      rintro ⟨resident, hresident, hweak⟩
      have hr : resident = parent := Finset.mem_singleton.mp hresident
      subst resident
      exact hold hweak
    have hfiltered :
        ({parent} : Finset (ECRuntime.BitString n)).filter
          (fun resident => ¬ strictDominates (lotz child) (lotz resident)) = ∅ := by
      simp [hstrict]
    change (if ∃ resident ∈ ({parent} : Finset (ECRuntime.BitString n)),
        weakDominates (lotz resident) (lotz child) then
          ({parent} : Finset (ECRuntime.BitString n))
        else insert child (({parent} : Finset (ECRuntime.BitString n)).filter
          (fun resident => ¬ strictDominates (lotz child) (lotz resident)))).card = 1
    rw [if_neg hreject, hfiltered]
    simp

end ECRuntimeMOCO
